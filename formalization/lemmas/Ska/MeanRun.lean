import lemmas.Ska.MeanSafeOf
import lemmas.Ska.DownParVRun
import lemmas.Ska.RunTreeFrame

/-!
# `MeanTieAsk` as a goal-stack run invariant: the family, its laws and the neutral steps (track W28k)

W28j's `MeanTie` and `SrcOut` (`MeanSafeOf.lean`) are facts of the state where `+soft-done` starts;
`checks/Ska/MeanRunCheck.lean` executes them, with a clause on the trees in flight, before and after
every sub-run.  This file states them as a goal-stack invariant (`MI`, a second consumer of the
calculus of `RawInvCLKUStack.lean` beside `DI`).

* `MeanTie.mono` along `TieKeep` (op definitions and keys of `cond` grow); `TieKeep` and `TieGrow` live in
  `TieGrow.lean` (moved there by track C9f: `NC` carries `TieGrow`, `NC.tg`), **`tieKeep_insertHop`**
  (`+insert-hop` moves the body to a label with no block).
* `MeanTreeAt`: the tree clause at one entry `(k, l)` (`MeanSureAt` at `k` and `l.sure`): for a `%mean`
  entry `c` at `k` whose head is not `k` (after its `+soft-bond`), the sure need of `l` is bunt or has
  the root of `c.ned` at a PURE PATH with no looks (`SureRoot`, `PRoot`; track W28l, was "a register of
  the need": a cut of `+leap` may leave such a root in one part and the rest of the need in the other),
  or the root is in `reqRegsC c` or `OpDefd` (`MeanRunCheck` mode 8192, also at every `%6` before
  `+leap`; the bunt tree and the entries between `+soft-new` and `+soft-bond` exempt).
* Track W28l: `needCut_proot`, `sureRoot_lzS` (one node of `+lazy-leap`), `leapKeeps_mean`, `MI.top`,
  **`mi_leap`** (`hleap`, an instance of `allE_leap` of `RunTreeFrame.lean`).
* **`MI`**: `MeanTie []` at every `%mean` entry with a `req`, `SrcOut`, the tree clause at every
  entry of every element of the stack, `LabLt`, and the key of every moved entry below `bo`.
  **`MI.frame`** (the frame of every field: `TieKeep`, `bo` grows, each new entry old, bunt or at a
  fresh label), `MI.subEl`, **`gFam_MI`** (the seven laws), `mi_gen0`, **`mi_neutral`** (an `NC` step
  that is `TieGrow`), **`mi_new`** (`+soft-new`: no `req`, its head its key), **`mi_same`** (`hsame`
  of `kuStepsGS_of` at the class `NCR`), and two fields: **`mi_hop`**, **`mi_drop`**.

* Track W28m: **`mi_split`** (`hsplit` from a state with no drop: the walk `allE_walkLoop` of
  `RunTreeFrame.lean` at `walkKeeps_split`, whose node fact is `splitSure_root`: a root at a pure path
  stays at one in a half, the other bunt, or `+split-need`'s `con` defines it), **`mi_simpleNext`**,
  **`mi_forl`** (`labLt_emitted`, `tieKeep_emit_lab`).
  `+into` is NOT an instance: `+into-sure` puts the look `axe` into every rest node, so a rest node at a
  live `%mean` key is neither bunt nor look-free (report W28m, section 3).

Not here (report W28k, section 7): the other fields of
`kuStepsGS_of`, and the finish (`+coerce-lazy` from `g2`, then `MeanTieAsk`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## What `MeanTie` reads of the state grows -/

/-- **`MeanTie` grows with the state** (at any final need). -/
theorem MeanTie.mono {fin : List Nat} {g g' : Comp.Gen Map} {c : SoftCall} (k : TieKeep g g') (h : MeanTie fin g c) :
    MeanTie fin g' c :=
  ⟨fun r hr => (h.1 r hr).imp_right (k.ops r), fun p hp => (h.2 p hp).imp (k.ops _) (Or.imp_left (k.cond _))⟩

/-- An op definition is at a block, so below `bo`. -/
theorem opDefd_lt {g : Comp.Gen Map} {r : Nat} (L : LabLt g) (h : OpDefd g.blocks r) :
    ∃ o i, o < g.bo ∧ DefSite g.blocks r (o, some i) := by
  obtain ⟨o, i, b, op, hb, hi, hd⟩ := h
  exact ⟨o, i, L o b hb, b, op, hb, hi, hd⟩

/-- **`+insert-hop` keeps what `MeanTie` reads** when its new label has no block: the body of `a`
moves to `o2`. -/
theorem tieKeep_insertHop {a o1 o2 : Nat} {g g' : Comp.Gen Map} {u : Unit} (h2 : HoonMap.get g.blocks o2 = Option.none)
    (e : insertHop a o1 o2 g = some (u, g')) : TieKeep g g' := by
  unfold insertHop at e
  split at e
  · cases e; exact TieKeep.refl g
  · obtain ⟨b0, hb0, e'⟩ := Option.bind_eq_some_iff.mp e
    split at e'
    · split at e'
      · cases e'
      · cases e'
        refine ⟨fun r hr => ?_, fun _ h => h⟩
        obtain ⟨k, i, b, op, hb, hi, hd⟩ := hr
        have hk2 : k ≠ o2 := fun h => by rw [h, h2] at hb; cases hb
        have ha2 : a ≠ o2 := fun h => by rw [h, h2] at hb0; cases hb0
        by_cases hk : k = a
        · subst hk
          rw [hb0] at hb; cases hb
          exact ⟨o2, i, ⟨[], b0.body, b0.fin⟩, op, by simp [HoonMap.get_put, Ne.symm ha2], hi, hd⟩
        · exact ⟨k, i, b, op, by simp [HoonMap.get_put, hk, hk2, hb], hi, hd⟩
    · cases e'

/-! ## The invariant -/

/-- **The root at a pure path of a need** (track W28l): `fromPath m a` with `m` rooted at `r` (`this r` or
`both r _ _`).  A cut of `+leap` leaves it whole in one part and nothing in the other (`needCut_proot`). -/
inductive PRoot : Need → Nat → Prop
  | this (r : Nat) : PRoot (Need.this r) r
  | both (r : Nat) (h t : Need) : PRoot (Need.both r h t) r
  | hd {p : Need} {r : Nat} : PRoot p r → PRoot (Need.pair p Need.none) r
  | tl {q : Need} {r : Nat} : PRoot q r → PRoot (Need.pair Need.none q) r

theorem PRoot.nmem {n : Need} {r : Nat} (h : PRoot n r) : NMem n r := by
  induction h with
  | this => exact rfl
  | both => exact Or.inl rfl
  | hd _ ih => exact Or.inl ih
  | tl _ ih => exact Or.inr ih

theorem PRoot.ne_none {n : Need} {r : Nat} (h : PRoot n r) : n ≠ Need.none := by
  cases h <;> exact fun e => by cases e

theorem proot_fromPath {m : Need} {r : Nat} (h : PRoot m r) : ∀ a, PRoot (fromPath m a) r := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a ≤ 1
    · rw [fromPath, dif_pos h1]; exact h
    · rw [fromPath_step m (by omega)]
      split
      · exact PRoot.hd (ih _ (mas_lt a (by omega)))
      · exact PRoot.tl (ih _ (mas_lt a (by omega)))

/-- **`+need-cut` of a need with the root at a pure path**: no cut, or the root's part whole and nothing
left, or nothing taken. -/
theorem needCut_proot {n : Need} {r : Nat} (h : PRoot n r) : ∀ {p : Nat} {cut : Option (Need × Need)},
    needCut p n = some cut → cut = Option.none ∨ (∃ don, cut = some (don, Need.none) ∧ PRoot don r) ∨
      cut = some (Need.none, n) := by
  induction h with
  | this x =>
    intro p cut e
    simp only [needCut] at e
    split at e <;> simp only [Option.some.injEq] at e <;> subst e
    · exact Or.inr (Or.inl ⟨_, rfl, PRoot.this x⟩)
    · exact Or.inl rfl
  | both x hh tt =>
    intro p cut e
    simp only [needCut] at e
    split at e <;> simp only [Option.some.injEq] at e <;> subst e
    · exact Or.inr (Or.inl ⟨_, rfl, PRoot.both x hh tt⟩)
    · exact Or.inl rfl
  | @hd q x hq ih =>
    intro p cut e
    simp only [needCut] at e
    split at e
    · simp only [Option.some.injEq] at e; subst e; exact Or.inr (Or.inl ⟨_, rfl, PRoot.hd hq⟩)
    split at e
    · cases e
    split at e
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp e
      rcases ih hk with rfl | ⟨d, rfl, hd⟩ | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨d, by simp [consNeed], hd⟩)
      · exact Or.inr (Or.inr (by simp [consNeed, hq.ne_none]))
    · split at e <;> simp only [Option.map_some, Option.some.injEq] at e <;> subst e <;>
        exact Or.inr (Or.inr (by simp [consNeed, hq.ne_none]))
  | @tl q x hq ih =>
    intro p cut e
    simp only [needCut] at e
    split at e
    · simp only [Option.some.injEq] at e; subst e; exact Or.inr (Or.inl ⟨_, rfl, PRoot.tl hq⟩)
    split at e
    · cases e
    split at e
    · split at e <;> simp only [Option.map_some, Option.some.injEq] at e <;> subst e <;>
        exact Or.inr (Or.inr (by simp [consNeed, hq.ne_none]))
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp e
      rcases ih hk with rfl | ⟨d, rfl, hd⟩ | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨d, by simp [consNeed], hd⟩)
      · exact Or.inr (Or.inr (by simp [consNeed, hq.ne_none]))

/-- **A sure need with no need and no looks** (`isBuntS` of `MeanRunCheck`; moved here from
`MeanRunCopy.lean` by track W28q: `splitSure_root` reads it). -/
def Quiet (sur : Sure S) : Prop := sur.ned = Need.none ∧ HoonSet.toList sur.lok = []

/-- **The sure need at an entry keeps the root of a `%mean` entry** (track W28l): no need, or the root at a
pure path of its need; no looks (track W28n: "no need and no looks" for "bunt", so that the join of two such
at `+copy`, `⟨none, uni ∅ ∅⟩`, is one). -/
def SureRoot (sur : Sure S) (r : Nat) : Prop :=
  (sur.ned = Need.none ∨ PRoot sur.ned r) ∧ HoonSet.toList sur.lok = []

theorem toList_empty : HoonSet.toList (HoonSet.empty : S) = [] :=
  List.eq_nil_iff_forall_not_mem.mpr HoonSet.mem_empty

theorem sureRoot_bunt (r : Nat) : SureRoot (Sure.bunt : Sure S) r := ⟨Or.inl rfl, toList_empty⟩

theorem leapLok_nil {p s : Nat} {lok : S} (h : HoonSet.toList lok = []) :
    leapLok p s lok = some (HoonSet.empty, HoonSet.empty) := by
  unfold leapLok; rw [h]; rfl

/-- **One node of `+lazy-leap` keeps `SureRoot`**: both parts of the cut. -/
theorem sureRoot_lzS {p s r : Nat} {sur sb sr : Sure S} {cut : Option (Need × Need)} (hc : needCut p sur.ned = some cut)
    (hs : lzS p s sur cut = some (sb, sr)) (h : SureRoot sur r) :
    SureRoot sb r ∧ SureRoot sr r ∧ (Quiet sb ∨ Quiet sr) := by
  have hl : HoonSet.toList sur.lok = [] := h.2
  cases cut with
  | none =>
    simp only [lzS, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨sureRoot_bunt r, h, Or.inl ⟨rfl, toList_empty⟩⟩
  | some dr =>
    obtain ⟨don, rec⟩ := dr
    simp only [lzS, leapLok_nil hl, Option.bind_some] at hs
    obtain ⟨nf, ef, hs⟩ := Option.map_eq_some_iff.mp hs
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hcases : (don = Need.none ∧ rec = Need.none) ∨ (PRoot don r ∧ rec = Need.none) ∨
        (don = Need.none ∧ PRoot rec r) := by
      rcases h with ⟨hn | hp, -⟩
      · rw [hn] at hc
        simp only [needCut] at hc
        split at hc <;> simp only [Option.some.injEq, Prod.mk.injEq] at hc <;> exact Or.inl ⟨hc.1.symm, hc.2.symm⟩
      · rcases needCut_proot hp hc with h1 | ⟨d, h1, h2⟩ | h1
        · cases h1
        · simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact Or.inr (Or.inl ⟨h2, rfl⟩)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact Or.inr (Or.inr ⟨rfl, hp⟩)
    rcases hcases with ⟨rfl, rfl⟩ | ⟨hd, rfl⟩ | ⟨rfl, hr⟩
    · simp only [needFrom, if_pos] at ef
      cases ef
      exact ⟨sureRoot_bunt r, sureRoot_bunt r, Or.inl ⟨rfl, toList_empty⟩⟩
    · unfold needFrom at ef
      rw [if_neg hd.ne_none] at ef
      split at ef
      · cases ef
      · cases ef
        exact ⟨⟨Or.inr (proot_fromPath hd s), toList_empty⟩, sureRoot_bunt r, Or.inr ⟨rfl, toList_empty⟩⟩
    · simp only [needFrom, if_pos] at ef
      cases ef
      exact ⟨sureRoot_bunt r, ⟨Or.inr hr, toList_empty⟩, Or.inl ⟨rfl, toList_empty⟩⟩

/-- **A quiet node of `+lazy-leap` makes quiet parts** (track W28q, for `OS`). -/
theorem lzS_quiet {p s : Nat} {sur sb sr : Sure S} {cut : Option (Need × Need)} (hc : needCut p sur.ned = some cut)
    (hs : lzS p s sur cut = some (sb, sr)) (h : Quiet sur) : Quiet sb ∧ Quiet sr := by
  have hl : HoonSet.toList sur.lok = [] := h.2
  cases cut with
  | none =>
    simp only [lzS, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨⟨rfl, toList_empty⟩, h⟩
  | some dr =>
    obtain ⟨don, rec⟩ := dr
    simp only [lzS, leapLok_nil hl, Option.bind_some] at hs
    obtain ⟨nf, ef, hs⟩ := Option.map_eq_some_iff.mp hs
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hn : don = Need.none ∧ rec = Need.none := by
      rw [h.1] at hc
      simp only [needCut] at hc
      split at hc <;> simp only [Option.some.injEq, Prod.mk.injEq] at hc <;> exact ⟨hc.1.symm, hc.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hn
    simp only [needFrom, if_pos] at ef
    cases ef
    exact ⟨⟨rfl, toList_empty⟩, ⟨rfl, toList_empty⟩⟩

/-- **The tree clause at one label and sure need** (tracks W28k, W28l; `MeanRunCheck`'s mode 8192): for a
`%mean` entry `c` keyed at `k` whose head is not `k` (after its `+soft-bond`), the root of `c.ned` is kept
by the sure need (`SureRoot`: bunt, or at a pure path with no looks; no ask is made at a bunt sure), or
is in a need of `c.req` (not as the source) or an op defines it. -/
def MeanSureAt (g : Comp.Gen Map) (sf : Map SoftCall) (k : Nat) (sur : Sure S) : Prop :=
  ∀ c, HoonMap.get sf k = some c → c.kin = 2 → c.head ≠ k → ∀ r, NRoot c.ned r →
    SureRoot sur r ∨ r ∈ reqRegsC c ∨ OpDefd g.blocks r

/-- **The tree clause at one entry** `(k, l)`: `MeanSureAt` at its label and sure need. -/
def MeanTreeAt (g : Comp.Gen Map) (sf : Map SoftCall) (p : Nat × Lazy S) : Prop := MeanSureAt g sf p.1 p.2.sure

/-- **`+lazy-leap` keeps the tree clause at every node** (`RunTreeFrame.lean`'s `LeapKeeps`). -/
theorem leapKeeps_mean {p s : Nat} {g : Comp.Gen Map} {sf : Map SoftCall} : LeapKeeps p s (MeanSureAt (S := S) g sf) := by
  intro o sur cut sb sr hc hs hQ
  constructor <;> intro c hc' hk hh r hr <;> rcases hQ c hc' hk hh r hr with h | h
  · exact Or.inl (sureRoot_lzS hc hs h).1
  · exact Or.inr h
  · exact Or.inl (sureRoot_lzS hc hs h).2.1
  · exact Or.inr h

/-- **The `%mean` run invariant over a goal stack** (track W28k): W28j's state part (`MeanTie []` at every
`%mean` entry with a `req`, `SrcOut`), the tree clause at every entry of every element of the stack,
every block below `bo` (what `TieGrow` reads), and every moved entry's key below `bo` (an entry at a
fresh label is new to the tree clause).  The ghost is not read. -/
structure MI {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  tie : ∀ o c, HoonMap.get s.soft o = some c → c.kin = 2 → c.req ≠ [] → MeanTie [] s.g c
  out : SrcOut s.soft
  tree : ∀ e ∈ Gs, ∀ p ∈ elEs e, MeanTreeAt s.g s.soft p
  lab : LabLt s.g
  /-- An entry whose head is not its key (moved by `+soft-bond` to an emitted label) is below `bo`. -/
  klt : ∀ k c, HoonMap.get s.soft k = some c → c.head ≠ k → k < s.g.bo
  /-- (track W28u, W28t's `hlabT`) Every entry of every element of the stack is at a label below `bo` (EXECUTED
  first: `checks/Ska/MeanRunCheck.lean`, `labB` / `holdB`).  So a label emitted later is new to the stack. -/
  elt : ∀ e ∈ Gs, ∀ p ∈ elEs e, p.1 < s.g.bo

/-- **No live `%mean` key from `bo` on** (`MI.klt`): the tree clause holds there of any sure need.  (Moved
here from `MeanRunCopy.lean` by track W28p: `MI.frame` takes it.) -/
theorem MI.fresh {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : MI Gs s) {g' : Comp.Gen Map} {k : Nat}
    (hk : s.g.bo ≤ k) (sur : Sure S) : MeanSureAt g' s.soft k sur :=
  fun c hc _ hh => absurd (D.klt k c hc hh) (Nat.not_lt.mpr hk)

/-- **`MI` after a step of the state and the stack** (the frame of every field): what `MeanTie` reads
grows (`TieKeep`), `bo` grows, and every entry of the new stack is an entry of the old one, or at a label below
the new `bo` (track W28u, `MI.elt`) and bunt or meeting the tree clause at the new state by itself (track W28p,
was "at a label from the old `bo` on": that is the instance `MI.fresh`; a label no live key is at,
`notLive_mean`, is another). -/
theorem MI.frame {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} {g' : Comp.Gen Map}
    (h : MI Gs s) (hk : TieKeep s.g g') (hl : LabLt g') (hbo : s.g.bo ≤ g'.bo)
    (hv : ∀ e' ∈ Gs', ∀ p ∈ elEs e', (∃ e ∈ Gs, p ∈ elEs e) ∨
      p.1 < g'.bo ∧ (p.2.sure = Sure.bunt ∨ MeanSureAt g' s.soft p.1 p.2.sure)) :
    MI Gs' ⟨g', s.soft⟩ where
  tie o c hc hq hr := (h.tie o c hc hq hr).mono hk
  out := h.out
  tree e' he' p hp c hc hkin hh r hr := by
    rcases hv e' he' p hp with ⟨e, he, hp'⟩ | ⟨-, hb | hf⟩
    · exact (h.tree e he p hp' c hc hkin hh r hr).imp_right (Or.imp_right (hk.ops r))
    · exact Or.inl (by rw [hb]; exact sureRoot_bunt r)
    · exact hf c hc hkin hh r hr
  lab := hl
  klt k c hc hh := Nat.lt_of_lt_of_le (h.klt k c hc hh) hbo
  elt e' he' p hp := by
    rcases hv e' he' p hp with ⟨e, he, hp'⟩ | ⟨hlt, -⟩
    · exact Nat.lt_of_lt_of_le (h.elt e he p hp') hbo
    · exact hlt

/-- **An entry's label is below any later `bo`** (`MI.elt`). -/
theorem MI.ltAt {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : MI Gs s) {e : GEl S Γ} (he : e ∈ Gs)
    {q : Nat × Lazy S} (hq : q ∈ elEs e) {B : Nat} (hB : s.g.bo ≤ B) : q.1 < B :=
  Nat.lt_of_lt_of_le (D.elt e he q hq) hB

/-- **The target of a `%next` element is below `bo`** (its tree is at the target: `MI.elt`). -/
theorem MI.tgtLt {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) {B : Nat} (hB : s.g.bo ≤ B) : th.there < B :=
  D.ltAt (q := (th.there, laz)) (List.mem_cons_self ..) (List.mem_append_left _ (List.mem_cons_self ..)) hB

/-- **The entries of a `%next` element's trees are below any later `bo`** (`MI.elt`). -/
theorem MI.entLt {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) {B : Nat} (hB : s.g.bo ≤ B) :
    ∀ l ∈ laz :: R, ∀ q ∈ entries l, q.1 < B := fun l hl q hq =>
  D.ltAt (List.mem_cons_self ..) (by
    rw [elEs_nextF, fEs]; exact List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_of_mem _ hq⟩) hB

/-- **A `%next` element's entries are below `B`** where its target and its trees' entries are. -/
theorem elEs_nextLt {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {B : Nat} (ht : th.there < B)
    (h : ∀ l ∈ laz :: R, ∀ q ∈ entries l, q.1 < B) : ∀ p ∈ elEs ((CGoalL.next laz th, R, γ) : GEl S Γ), p.1 < B := by
  intro p hp
  rw [elEs_nextF, fEs] at hp
  obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp
  rcases List.mem_cons.mp hpl with rfl | hq
  · exact ht
  · exact h l hl p hq


/-- **`MI` at another stack**: every entry of its trees is an entry of a tree of `Gs`, or bunt at a label below
`bo`. -/
theorem MI.subEl {Γ Γ' : Type} {Gs : List (GEl S Γ)} {Gs' : List (GEl S Γ')} {s : GenSf Map} (h : MI Gs s)
    (hv : ∀ e' ∈ Gs', ∀ p ∈ elEs e', (∃ e ∈ Gs, p ∈ elEs e) ∨ p.1 < s.g.bo ∧ p.2.sure = Sure.bunt) : MI Gs' s :=
  h.frame (TieKeep.refl _) h.lab (Nat.le_refl _) fun e' he' p hp => (hv e' he' p hp).imp_right fun h => ⟨h.1, Or.inl h.2⟩

/-- **`MI` at a new top element, at one state**: the tree clause at every entry of its trees, each at a label
below `bo`. -/
theorem MI.top {Γ : Type} {e e' : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : MI (e :: Gs) s)
    (h : AllE (MeanSureAt s.g s.soft) (elEs e')) (hl : ∀ p ∈ elEs e', p.1 < s.g.bo) : MI (e' :: Gs) s where
  tie := D.tie
  out := D.out
  tree x hx p hp := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h p hp
    · exact D.tree x (List.mem_cons_of_mem _ hx) p hp
  lab := D.lab
  klt := D.klt
  elt x hx p hp := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hl p hp
    · exact D.elt x (List.mem_cons_of_mem _ hx) p hp

/-- The entries of a `%next` element: the goal's tree and each rider's, at the target. -/
theorem elEs_next {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) :
    elEs ((CGoalL.next laz th, R, γ) : GEl S Γ) = treeEs laz th.there ++ R.flatMap fun r => treeEs r th.there := rfl

/-- The bunt tree's entries are bunt, at the target (track W28u: the label too). -/
theorem treeEs_bunt {t : Nat} {p : Nat × Lazy S} (h : p ∈ treeEs (ofSure (Sure.bunt : Sure S)) t) :
    p.1 = t ∧ p.2.sure = Sure.bunt := by
  simp only [treeEs, entries_ofSure, List.mem_singleton] at h
  subst h; exact ⟨rfl, rfl⟩

/-- **`MI` meets the laws of a goal-indexed invariant** (`GFam`, seven): the stack is read as the
collection of its entries (`perm`, `swap`: a rider and the goal's tree alike at the target); the goal
`shelve` leaves is bunt; `dup0` pushes a goal with no tree; frames add nothing; the ghost is not read. -/
theorem gFam_MI {Γ : Type} : GFam (S := S) (Γ := Γ) (MI (Map := Map)) where
  perm s hp h := h.subEl fun e' he' p hp' => Or.inl ⟨e', hp.symm.subset he', hp'⟩
  swap {a b th R γ Gs} s h := by
    refine h.subEl fun e' he' p hp => Or.inl ?_
    rcases List.mem_cons.mp he' with rfl | he'
    · refine ⟨_, List.mem_cons_self .., ?_⟩
      simp only [elEs_next, List.flatMap_cons, List.mem_append] at hp ⊢
      rcases hp with hp | hp | hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inl hp
      · exact Or.inr (Or.inr hp)
    · exact ⟨e', List.mem_cons_of_mem _ he', hp⟩
  shelve {a th R γ Gs} s h := by
    refine h.subEl fun e' he' p hp => ?_
    rcases List.mem_cons.mp he' with rfl | he'
    · simp only [elEs_next, List.flatMap_cons, List.mem_append] at hp
      rcases hp with hp | hp | hp
      · exact Or.inr ⟨(treeEs_bunt hp).1 ▸ h.tgtLt (Nat.le_refl _), (treeEs_bunt hp).2⟩
      · exact Or.inl ⟨_, List.mem_cons_self .., by rw [elEs_next]; exact List.mem_append_left _ hp⟩
      · exact Or.inl ⟨_, List.mem_cons_self .., by rw [elEs_next]; exact List.mem_append_right _ hp⟩
    · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', hp⟩
  dup0 {G R γ Gs} s hG h := by
    refine h.subEl fun e' he' p hp => Or.inl ?_
    rcases List.mem_cons.mp he' with rfl | he'
    · cases G with
      | next laz th => exact absurd rfl (hG laz th)
      | pick y n => simp [elEs, gTree] at hp
      | done => simp [elEs, gTree] at hp
    · exact ⟨e', he', hp⟩
  enter {g R γ0 Gs} s h := by
    refine ⟨γ0, h.subEl fun e' he' p hp => Or.inl ?_⟩
    simp only [List.mem_cons] at he'
    rcases he' with rfl | rfl | he'
    · exact ⟨_, List.mem_cons_self .., hp⟩
    · simp [elEs_done] at hp
    · exact ⟨e', List.mem_cons_of_mem _ he', hp⟩
  leave {x R γ γ0 Gs} s h := by
    refine h.subEl fun e' he' p hp => Or.inl ?_
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., hp⟩
    · exact ⟨e', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'), hp⟩
  reset {g R γ Gs} s h := ⟨γ, h⟩

/-- **`MI` where the run starts**: no block, the empty soft map, the goal `%done` with no rider. -/
theorem mi_gen0 {Γ : Type} (γ : Γ) :
    MI (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) where
  tie := fun o c hc => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hc
  out := fun k c hc => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hc
  tree := fun e he p hp => by
    simp only [List.mem_singleton] at he; subst he
    simp [elEs, gTree] at hp
  lab := fun k b hb => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  klt := fun k c hc => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hc
  elt := fun e he p hp => by
    simp only [List.mem_singleton] at he; subst he
    simp [elEs, gTree] at hp

/-- **A neutral step that keeps what `MeanTie` reads keeps `MI`** at any stack: the soft map and the
stack are the same, `TieKeep`, `FreshNJ` keeps `LabLt`. -/
theorem mi_neutral {Γ : Type} {Gs : List (GEl S Γ)} {α : Type} {m : CM Map α} (hm : FreshNJ m) (ho : TieGrow m)
    {s : GenSf Map} {x : α} {g' : Comp.Gen Map} (e : m s.g = some (x, g')) (D : MI Gs s) : MI Gs ⟨g', s.soft⟩ :=
  have F := hm s.g x g' D.lab e
  D.frame (ho s.g x g' D.lab e) F.2.1 F.1 fun e' he' p hp => Or.inl ⟨e', he', hp⟩

/-- **`+soft-new` keeps `MI`**: the new entry has no `req` and its head is its key. -/
theorem mi_new {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {o : Nat} {c : SoftCall} (hc : c.req = [])
    (hh : c.head = o) (D : MI Gs s) : MI Gs ⟨s.g, HoonMap.put s.soft o c⟩ where
  tie k c' hk := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · cases hk; exact fun _ hq => absurd hc hq
    · exact D.tie k c' hk
  out k c' hk := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · cases hk; rw [hc]; exact fun q hq => by cases hq
    · exact D.out k c' hk
  tree e he p hp c' hk := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · rename_i e1; cases hk; exact fun _ hh' => absurd (hh.trans e1.symm) hh'
    · exact D.tree e he p hp c' hk
  lab := D.lab
  klt k c' hk := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · rename_i e1; cases hk; exact fun hh' => absurd (hh.trans e1.symm) hh'
    · exact D.klt k c' hk
  elt := D.elt

/-- **`hsame` of `kuStepsGS_of` at `MI`**, at the class `NCR` of the goal-stack run (`NC` carries `TieGrow`
since track C9f, `NC.tg`) and flag `False` (`+forl`, `+soft-ask` and the move of `+soft-bond` are asked at
the stack-level fields). -/
theorem mi_same {Γ : Type} (Gs : List (GEl S Γ)) :
    KUStepsIS S Map (MI (Map := Map) Gs) (fun _ => []) (fun _ m => NCR m) False where
  neutral := fun hm hr s x s' p e D _ => by
    unfold liftS at e
    obtain ⟨⟨a, g'⟩, e', h'⟩ := Option.map_eq_some_iff.mp e
    cases h'
    exact mi_neutral hm.1.fnj hm.1.tg e' D
  forl := False.elim
  ask := False.elim
  new := fun _ _ _ hc hh D => mi_new hc hh D
  move := False.elim
  pot := softPot_nil

/-! ## Two fields of `kuStepsGS_of` -/

/-- **`hhop` at `MI`**: a hop block to the top's target retargets its tree to the new label, which is
`bo` before the step (no moved entry is keyed there); the entries below the root are the old ones. -/
theorem mi_hop {Γ : Type} (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hb : b.par = []) (hj : ∀ j ∈ getJmps b.fin, NoA j) (hf : b.fin = Termin.hop th) (s : GenSf Map) (o : Nat)
    (s' : GenSf Map) (e : liftS (emit b : CM Map Nat) s = some (o, s')) (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) :
    MI ((CGoalL.next laz (jmp0 o), R, γ) :: Gs) s' := by
  unfold liftS at e
  obtain ⟨⟨a, g'⟩, e', h'⟩ := Option.map_eq_some_iff.mp e
  cases h'
  obtain ⟨rfl, hg'⟩ := emit_lab e'
  have hlt : s.g.bo < g'.bo := by rw [hg', emitted_bo]; exact Nat.lt_succ_self _
  obtain ⟨hbo, hl, -, -⟩ := FreshNJ.emit' hj s.g _ g' D.lab e'
  refine D.frame (tieGrow_emit b s.g _ g' D.lab e') hl hbo fun e1 he1 p hp => ?_
  rcases List.mem_cons.mp he1 with rfl | he1
  · rw [elEs_next] at hp
    simp only [List.mem_append, treeEs, List.mem_cons, List.mem_flatMap] at hp
    rcases hp with (rfl | hp) | ⟨r, hr, rfl | hp⟩
    · exact Or.inr ⟨hlt, Or.inr (D.fresh (Nat.le_refl _) _)⟩
    · exact Or.inl ⟨_, List.mem_cons_self .., by
        rw [elEs_next]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)⟩
    · exact Or.inr ⟨hlt, Or.inr (D.fresh (Nat.le_refl _) _)⟩
    · exact Or.inl ⟨_, List.mem_cons_self .., by
        rw [elEs_next]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_of_mem _ hp⟩)⟩
  · exact Or.inl ⟨e1, List.mem_cons_of_mem _ he1, hp⟩

/-- **`hdrop` at `MI`**: the top's tree is replaced by the bunt tree; the riders stay at the target (any tree:
track W28t dropped the unused premise `noneEquivalentL laz`, `mo_mede` uses it after `+mede`). -/
theorem mi_drop {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map)
    (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) :
    MI ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s :=
  D.subEl fun e1 he1 p hp => by
    rcases List.mem_cons.mp he1 with rfl | he1
    · rw [elEs_next, List.mem_append] at hp
      rcases hp with hp | hp
      · exact Or.inr ⟨(treeEs_bunt hp).1 ▸ D.tgtLt (Nat.le_refl _), (treeEs_bunt hp).2⟩
      · exact Or.inl ⟨_, List.mem_cons_self .., by rw [elEs_next]; exact List.mem_append_right _ hp⟩
    · exact Or.inl ⟨e1, List.mem_cons_of_mem _ he1, hp⟩

/-! ## `+leap` (track W28l) -/

/-- **`hleap` of `kuStepsGS_of` at `MI`** (a law): the rest and the parts, rooted at the target, meet the
tree clause where the goal's tree does (`allE_leap` of `RunTreeFrame.lean` at `MeanSureAt`, kept by every
node: `leapKeeps_mean`); the old riders are kept. -/
theorem mi_leap {Γ : Type} (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (h : leap laz q r = some (some (rest, bys)))
    (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) : MI ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s := by
  have T : AllE (MeanSureAt s.g s.soft) (fEs (laz :: R) th.there) := by
    rw [← elEs_nextF laz th R γ]; exact fun p hp => D.tree _ (List.mem_cons_self ..) p hp
  rw [fEs, List.flatMap_cons, AllE.append] at T
  have A := allE_leap (fun _ _ => leapKeeps_mean) (fun c _ _ _ r _ => Or.inl (sureRoot_bunt r)) h T.1
  have TL : AllE (fun k (_ : Sure S) => k < s.g.bo) (fEs (laz :: R) th.there) := by
    rw [← elEs_nextF laz th R γ]; exact fun p hp => D.elt _ (List.mem_cons_self ..) p hp
  rw [fEs, List.flatMap_cons, AllE.append] at TL
  have AL := allE_leap (Q := fun k (_ : Sure S) => k < s.g.bo) (fun _ _ _ _ _ _ _ _ _ h => ⟨h, h⟩)
    (D.tgtLt (Nat.le_refl _)) h TL.1
  refine MI.top D ?_ (show AllE (fun k (_ : Sure S) => k < s.g.bo) _ from ?_) <;>
    rw [elEs_nextF, ← List.cons_append, fEs, List.flatMap_append, AllE.append]
  · exact ⟨A, T.2⟩
  · exact ⟨AL, TL.2⟩

/-! ## A wrapped root: `+lazy-bound`, `+past-if`, `+past` (track W28l) -/

/-- **What a step that wraps the top's tree keeps** (track W28o, for the cross-tree clause `OS`): every op
definition, the soft map, and the new tree's entries are the old ones and some at the fresh `bo`, up to order
(track W28r: positional, `Ins`, so that the within-tree clause is kept). -/
def WrapKeep (s s' : GenSf Map) (laz laz' : Lazy S) : Prop :=
  TieKeep s.g s'.g ∧ s'.soft = s.soft ∧ Ins (fun y => y.1 = s.g.bo) (entries laz) (entries laz')

theorem WrapKeep.refl (s : GenSf Map) (laz : Lazy S) : WrapKeep s s laz laz :=
  ⟨TieKeep.refl _, rfl, Ins.refl _ _⟩

/-- **The entries of a wrapped root, positionally** (track W28r; `wrapEs`'s shape): a bond at `o` beside forks
and bonds whose entries with the bond's are the old ones up to order. -/
theorem ins_wrap {laz Y : Lazy S} {o : Nat} {F : List (ForkE S)} {B : List (Nat × Lazy S)}
    (h : (entries Y ++ bondEntries B ++ forkEntries F).Perm (entries laz)) :
    Ins (fun y => y.1 = o) (entries laz) (entries (mk Sure.bunt F ((o, Y) :: B))) := by
  have hE : entries (mk (Sure.bunt : Sure S) F ((o, Y) :: B)) = (o, Y) :: (entries Y ++ bondEntries B ++ forkEntries F) := by
    rw [entries_parts]; simp [bondEntries]
  rw [hE]
  exact ⟨[(o, Y)], fun y hy => by rw [List.mem_singleton.mp hy], h.cons _⟩

/-- **An emit, then a `+set-tag` of its label**: the label is below the new `bo` (track W28u). -/
theorem emitTag_lt {b : Blob} {region : List Nat} {g g1 g2 : Comp.Gen Map} {o : Nat} {u : Unit}
    (e1 : (emit b : CM Map Nat) g = some (o, g1)) (e2 : (setTag o region : CM Map Unit) g1 = some (u, g2)) :
    o < g2.bo := by
  obtain ⟨rfl, rfl⟩ := emit_lab e1
  rw [setTag_apply, Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨-, rfl⟩ := e2
  simp [emitted_bo]

/-- **A wrapped root at `MI`** (`di_nextStep`'s counterpart for `+lazy-bound`, `+past-if`, `+past`): an `NC`
step to a new `%next` top at the fresh hop `o` (`bo` before the step) whose tree has `wrapEs`'s shape;
the riders move to `o`.  Every new entry is old or at `o`, where no moved entry is keyed (`klt`). -/
theorem mi_wrap {Γ : Type} {laz laz' : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {α : Type}
    {m : CM Map α} (hm : NC m) {s : GenSf Map} {x : α} {g' : Comp.Gen Map} (e : m s.g = some (x, g'))
    (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) {o : Nat} (ho : o = s.g.bo)
    (hw : ∀ y ∈ treeEs laz' o, (y.1 = o ∧ (y.2.sure = laz.sure ∨ y.2.sure = Sure.bunt)) ∨ y ∈ entries laz)
    (hp : Ins (fun y => y.1 = o) (entries laz) (entries laz')) (hlt : o < g'.bo) :
    MI ((CGoalL.next laz' (jmp0 o), R, γ) :: Gs) ⟨g', s.soft⟩ ∧ WrapKeep s ⟨g', s.soft⟩ laz laz' := by
  have F := hm.fnj s.g x g' D.lab e
  have old : ∀ l ∈ laz :: R, ∀ y ∈ entries l, ∃ e ∈ (CGoalL.next laz th, R, γ) :: Gs, y ∈ elEs e := fun l hl y hy =>
    ⟨_, List.mem_cons_self .., by rw [elEs_nextF, fEs]; exact List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_of_mem _ hy⟩⟩
  refine ⟨?_, hm.tg s.g x g' D.lab e, rfl, by rw [← ho]; exact hp⟩
  refine D.frame (hm.tg s.g x g' D.lab e) F.2.1 F.1 fun e1 he1 p hp => ?_
  rcases List.mem_cons.mp he1 with rfl | he1
  · rw [elEs_nextF, fEs] at hp
    obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp
    rcases List.mem_cons.mp hl with rfl | hl
    · rcases hw p hpl with ⟨h1, -⟩ | h2
      · exact Or.inr ⟨by rw [h1]; exact hlt, Or.inr (D.fresh (by rw [h1, ho]; exact Nat.le_refl _) _)⟩
      · exact Or.inl (old _ (List.mem_cons_self ..) p h2)
    · rw [treeEs, List.mem_cons] at hpl
      rcases hpl with rfl | hpe
      · exact Or.inr ⟨hlt, Or.inr (D.fresh (by rw [ho]; exact Nat.le_refl _) _)⟩
      · exact Or.inl (old l (List.mem_cons_of_mem _ hl) p hpe)
  · exact Or.inl ⟨e1, List.mem_cons_of_mem _ he1, hp⟩

/-- **`hlazyBound` of `kuStepsGS_of` at `MI`** (`mi_wrap`, the shape `wrapEs` as at `DI`). -/
theorem mi_lazyBound {Γ : Type} (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (Comp.lazyBound nex region) s = some (x, s')) (D : MI ((nex.goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarR nex.laz)) : MI ((x.goal, R, γ) :: Gs) s' ∧ WrapKeep s s' nex.laz x.laz := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have e0 := e'
  unfold Comp.lazyBound at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  obtain ⟨u, g2, e2, e0⟩ := bind_some e0
  have ho : o = s.g.bo := by rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1; exact e1.1.symm
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact mi_wrap (laz := nex.laz) (th := nex.th) (nc_lazyBound nex region hn) e' D ho
      (wrapEs rfl fun y hy => by simpa [bondEntries, forkEntries] using hy)
      (ins_wrap (F := []) (B := []) (List.Perm.of_eq (by simp [bondEntries, forkEntries]))) (emitTag_lt e1 e2)
  · rename_i hne; exact absurd hn hne

/-- **`hpastIf` of `kuStepsGS_of` at `MI`**: the goal kept, or `mi_wrap` at `pastIf_wrapEs`. -/
theorem mi_pastIf {Γ : Type} (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (hL : LL nex.laz s.g) (e : liftS (pastIfL snd nex nom region) s = some (x, s')) (D : MI ((nex.goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarR nex.laz)) : MI ((x.goal, R, γ) :: Gs) s' ∧ WrapKeep s s' nex.laz x.laz := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have e0 := e'
  unfold pastIfL at e0
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact ⟨D, WrapKeep.refl s nex.laz⟩
  · obtain ⟨o, g1, e1, e0⟩ := bind_some e0
    obtain ⟨u, g2, e2, e0⟩ := bind_some e0
    have ho : o = s.g.bo := by rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1; exact e1.1.symm
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact mi_wrap (laz := nex.laz) (th := nex.th) (nc_pastIfL snd nex nom region hn) e' D ho (pastIf_wrapEs nex.laz o)
      (ins_wrap (List.Perm.of_eq (by rw [entries_parts nex.laz]; simp [entries, bondEntries, forkEntries])))
      (emitTag_lt e1 e2)

/-- **`hpast` of `kuStepsGS_of` at `MI`**: the goal kept, or `mi_wrap` at `past_wrapEs`. -/
theorem mi_past {Γ : Type} (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA nex.th) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (hL : LL nex.laz s.g) (e : liftS (pastL cod nex nom region) s = some (x, s')) (D : MI ((nex.goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarR nex.laz)) : MI ((x.goal, R, γ) :: Gs) s' ∧ WrapKeep s s' nex.laz x.laz := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have e0 := e'
  unfold pastL at e0
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact ⟨D, WrapKeep.refl s nex.laz⟩
  · cases hh : hinted cod nom with
    | none => simp [hh] at e0
    | some b =>
    cases b with
    | false =>
      simp only [hh, pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      exact ⟨D, WrapKeep.refl s nex.laz⟩
    | true =>
      simp only [hh] at e0
      obtain ⟨o, g1, e1, e0⟩ := bind_some e0
      obtain ⟨u, g2, e2, e0⟩ := bind_some e0
      have ho : o = s.g.bo := by rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1; exact e1.1.symm
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      exact mi_wrap (laz := nex.laz) (th := nex.th) (nc_pastL cod nex nom region hn) e' D ho (past_wrapEs nex.laz o)
        (ins_wrap (by rw [entries_parts nex.laz]; simpa [entries, bondEntries, forkEntries] using List.perm_append_comm))
        (emitTag_lt e1 e2)

/-! ## `+past-fork` (track W28l; a law: the state is kept) -/

/-- **`hpastFork` of `kuStepsGS_of` at `MI`**: the rider keeps its sure need at the goal's targets, and
its entries are old or bunt (`pastFork_entries`, shared with `di_pastFork`). -/
theorem mi_pastFork {Γ : Type} (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (G : CGoalL S) (R : List (Lazy S))
    (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : Lazy S) (s' : GenSf Map)
    (e : liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S)) s = some (x, s')) (D : MI ((G, laz :: R, γ) :: Gs) s) :
    MI ((G, x :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold liftO at e'
  obtain ⟨y, hy, e2⟩ := Option.map_eq_some_iff.mp e'
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  obtain ⟨hs, he⟩ := pastFork_entries hy
  have hold : ∀ q ∈ gTree G ++ (riderEs G laz ++ R.flatMap (riderEs G)), MeanSureAt s.g s.soft q.1 q.2.sure :=
    fun q hq => D.tree _ (List.mem_cons_self ..) q (by unfold elEs; rw [List.flatMap_cons]; exact hq)
  have holdL : ∀ q ∈ gTree G ++ (riderEs G laz ++ R.flatMap (riderEs G)), q.1 < s.g.bo :=
    fun q hq => D.elt _ (List.mem_cons_self ..) q (by unfold elEs; rw [List.flatMap_cons]; exact hq)
  have hlab : ∀ p ∈ elEs ((G, y :: R, γ) : GEl S Γ), p.1 < s.g.bo := fun p hp => by
    unfold elEs at hp
    rw [List.flatMap_cons] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact holdL p (List.mem_append_left _ hp)
    rcases List.mem_append.mp hp with hp | hp
    · rw [riderEs, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨t, ht, rfl⟩ | hp
      · exact holdL (t, laz) (List.mem_append_right _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))))
      · exact pastFork_lab (Q := (· < s.g.bo)) hy (fun q hq =>
          holdL q (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hq)))) p hp
    · exact holdL p (List.mem_append_right _ (List.mem_append_right _ hp))
  refine MI.top D (fun p hp => ?_) hlab
  unfold elEs at hp
  rw [List.flatMap_cons] at hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hold p (List.mem_append_left _ hp)
  rcases List.mem_append.mp hp with hp | hp
  · rw [riderEs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨t, ht, rfl⟩ | hp
    · have h := hold (t, laz) (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))))
      show MeanSureAt s.g s.soft t y.sure
      rw [hs]; exact h
    · rcases he p hp with h | h
      · exact hold p (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h)))
      · exact fun c _ _ _ r _ => Or.inl (by rw [h]; exact sureRoot_bunt r)
  · exact hold p (List.mem_append_right _ (List.mem_append_right _ hp))

/-! ## `+split` (track W28m: the walk of `RunTreeFrame.lean` at `MeanSureAt`) -/

/-- `+must` keeps the blocks and the drop flag (it only allocates). -/
theorem must_state {n : Need} {g g' : Comp.Gen Map} {x : Nat × Need} (e : (must n : CM Map (Nat × Need)) g = some (x, g')) :
    g'.drop = g.drop ∧ g'.blocks = g.blocks := by
  cases n <;> simp only [must, bind_apply, re_apply, Option.bind_some, pure_apply, Option.some.injEq,
    Prod.mk.injEq] at e <;> obtain ⟨-, rfl⟩ := e <;> exact ⟨rfl, rfl⟩

/-- An op put in front of block `o` defines its destination. -/
theorem opDefd_front {g : Comp.Gen Map} {o : Nat} {b : Blob} (op : Pole) {r : Nat} (hr : aliasDst op = some r) :
    OpDefd (HoonMap.put g.blocks o { b with body := [op] ++ b.body }) r :=
  ⟨o, 0, { b with body := [op] ++ b.body }, op, by simp [HoonMap.get_put], by simp, hr⟩

/-- **`+split-need` at a need rooted at `r`** (`this r`, `both r _ _`) puts `con` into `r` at `o`, so an
op defines `r`; at `pair p q` and `none` it keeps the state.  The drop flag is kept. -/
theorem splitNeed_state {n : Need} {o : Nat} {g g' : Comp.Gen Map} {x : Need × Need} (hd : g.drop = false)
    (e : splitNeed n o g = some (x, g')) :
    g'.drop = false ∧ (∀ r, NRoot n r → OpDefd g'.blocks r) ∧
      (∀ p q, n = Need.pair p q → x = (p, q) ∧ g' = g) ∧ (n = Need.none → x = (Need.none, Need.none) ∧ g' = g) := by
  cases n with
  | none =>
    simp only [splitNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hd, fun r hr => hr.elim, fun p q h => (by cases h), fun _ => ⟨rfl, rfl⟩⟩
  | pair p q =>
    simp only [splitNeed, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hd, fun r hr => hr.elim, fun p' q' h => (by cases h; exact ⟨rfl, rfl⟩), fun h => (by cases h)⟩
  | this r0 =>
    unfold splitNeed at e
    obtain ⟨h, g1, e1, e⟩ := bind_some e
    obtain ⟨t, g2, e2, e⟩ := bind_some e
    obtain ⟨u, g3, e3, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [re_apply, Option.some.injEq, Prod.mk.injEq] at e1 e2
    obtain ⟨-, rfl⟩ := e1
    obtain ⟨-, rfl⟩ := e2
    obtain ⟨b, -, rfl⟩ := addOps_spec e3 hd
    exact ⟨hd, fun r hr => (by cases hr; exact opDefd_front _ rfl), fun p q h => (by cases h), fun h => (by cases h)⟩
  | both r0 h0 t0 =>
    unfold splitNeed at e
    obtain ⟨h, g1, e1, e⟩ := bind_some e
    obtain ⟨t, g2, e2, e⟩ := bind_some e
    obtain ⟨u, g3, e3, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have d2 : g2.drop = false := by rw [(must_state e2).1, (must_state e1).1, hd]
    obtain ⟨b, -, rfl⟩ := addOps_spec e3 d2
    exact ⟨d2, fun r hr => (by cases hr; exact opDefd_front _ rfl), fun p q h => (by cases h), fun h => (by cases h)⟩

/-- `+split-sure`'s fold of the looks over no looks. -/
theorem splitLok_nil {lok : S} (h : HoonSet.toList lok = []) : splitLok lok = some (HoonSet.empty, HoonSet.empty) := by
  unfold splitLok; rw [h]; rfl

/-- `+split-sure` keeps the drop flag off. -/
theorem splitSure_drop {s : Sure S} {o : Nat} {g g' : Comp.Gen Map} {sh st : Sure S} (hd : g.drop = false)
    (e : splitSure s o g = some ((sh, st), g')) : g'.drop = false := by
  unfold splitSure at e
  obtain ⟨⟨lh, lt⟩, -, e0⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨⟨nh, nt⟩, g1⟩, e1, e2⟩ := Option.map_eq_some_iff.mp e0
  simp only [Prod.mk.injEq] at e2
  obtain ⟨-, rfl⟩ := e2
  exact (splitNeed_state hd e1).1

/-- **One node of `+split` and a root kept at a pure path** (`SureRoot`): both halves keep it and one of
them is quiet (one at a pure path, the other bunt; a bunt node gives bunt halves), or the node is the root
and `+split-need`'s `con` defines it.  (Track W28q: "one of them is quiet" added, for `OS`.) -/
theorem splitSure_root {s : Sure S} {o r : Nat} {g g' : Comp.Gen Map} {sh st : Sure S} (hd : g.drop = false)
    (e : splitSure s o g = some ((sh, st), g')) (h : SureRoot s r) :
    (SureRoot sh r ∧ SureRoot st r ∧ (Quiet sh ∨ Quiet st)) ∨ OpDefd g'.blocks r := by
  rcases s with ⟨n, lk⟩
  unfold splitSure at e
  obtain ⟨⟨lh, lt⟩, hlk, e0⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨⟨nh, nt⟩, g1⟩, e1, e2⟩ := Option.map_eq_some_iff.mp e0
  simp only [Prod.mk.injEq] at e2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e2
  obtain ⟨-, hdef, hpair, hnone⟩ := splitNeed_state hd e1
  obtain ⟨hn | hp, hl⟩ := h
  · dsimp only at hn hl
    subst hn
    rw [splitLok_nil hl, Option.some.injEq, Prod.mk.injEq] at hlk
    obtain ⟨rfl, rfl⟩ := hlk
    obtain ⟨hx, -⟩ := hnone rfl
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact Or.inl ⟨sureRoot_bunt r, sureRoot_bunt r, Or.inl ⟨rfl, toList_empty⟩⟩
  · rw [splitLok_nil hl, Option.some.injEq, Prod.mk.injEq] at hlk
    obtain ⟨rfl, rfl⟩ := hlk
    cases hp with
    | this => exact Or.inr (hdef _ rfl)
    | both => exact Or.inr (hdef _ rfl)
    | hd hp' =>
      obtain ⟨hx, -⟩ := hpair _ _ rfl
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact Or.inl ⟨⟨Or.inr hp', toList_empty⟩, sureRoot_bunt r, Or.inr ⟨rfl, toList_empty⟩⟩
    | tl hq' =>
      obtain ⟨hx, -⟩ := hpair _ _ rfl
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact Or.inl ⟨sureRoot_bunt r, ⟨Or.inr hq', toList_empty⟩, Or.inl ⟨rfl, toList_empty⟩⟩

/-- **A quiet node of `+split` makes quiet halves** (track W28q, for `OS`). -/
theorem splitSure_quiet {s : Sure S} {o : Nat} {g g' : Comp.Gen Map} {sh st : Sure S} (hd : g.drop = false)
    (e : splitSure s o g = some ((sh, st), g')) (h : Quiet s) : Quiet sh ∧ Quiet st := by
  rcases s with ⟨n, lk⟩
  unfold splitSure at e
  obtain ⟨⟨lh, lt⟩, hlk, e0⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨⟨nh, nt⟩, g1⟩, e1, e2⟩ := Option.map_eq_some_iff.mp e0
  simp only [Prod.mk.injEq] at e2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e2
  obtain ⟨-, -, -, hnone⟩ := splitNeed_state hd e1
  obtain ⟨hn, hl⟩ := h
  dsimp only at hn hl
  subst hn
  rw [splitLok_nil hl, Option.some.injEq, Prod.mk.injEq] at hlk
  obtain ⟨rfl, rfl⟩ := hlk
  obtain ⟨hx, -⟩ := hnone rfl
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  exact ⟨⟨rfl, toList_empty⟩, ⟨rfl, toList_empty⟩⟩

/-- **The walk's preorder at `MI`**: from a state with its blocks below `bo`, what `MeanTie` reads grows and
the blocks stay below `bo`; the drop flag is kept. -/
def SplitK (g g' : Comp.Gen Map) : Prop := (LabLt g → TieKeep g g' ∧ LabLt g') ∧ g'.drop = g.drop

/-- **The walk's clause at `MI`**: no drop, the blocks below `bo`, and the tree clause. -/
def SplitQ (sf : Map SoftCall) (g : Comp.Gen Map) (k : Nat) (sur : Sure S) : Prop :=
  g.drop = false ∧ LabLt g ∧ MeanSureAt g sf k sur

/-- **One node of `+split` keeps the tree clause**: a root at a pure path stays at one in a half (the other
bunt), a root at the node is defined by `+split-need`'s `con`, a bunt node gives bunt halves. -/
theorem walkKeeps_split (sf : Map SoftCall) :
    WalkKeeps (Map := Map) (splitSure (S := S)) SplitK (SplitQ sf) where
  refl g := ⟨fun L => ⟨TieKeep.refl g, L⟩, rfl⟩
  trans a b := ⟨fun L => have x := a.1 L; have y := b.1 x.2; ⟨x.1.trans y.1, y.2⟩, b.2.trans a.2⟩
  mono k o s h :=
    have x := k.1 h.2.1
    ⟨k.2.trans h.1, x.2, fun c hc hkin hh r hr => (h.2.2 c hc hkin hh r hr).imp_right (Or.imp_right (x.1.ops r))⟩
  node s o g g' sh st e h := by
    obtain ⟨hd, L, hM⟩ := h
    have F := FreshNJ.ofQM (qm_splitSure s o) g _ g' L e
    have T := tieGrow_ofSim (FreshNJ.ofQM (qm_splitSure s o)) (simM_splitSure s o) (kc_splitSure s o) g _ g' L e
    have d1 := splitSure_drop hd e
    refine ⟨⟨fun _ => ⟨T, F.2.1⟩, d1.trans hd.symm⟩, ⟨d1, F.2.1, ?_⟩, ⟨d1, F.2.1, ?_⟩⟩ <;>
      intro c hc hkin hh r hr <;> rcases hM c hc hkin hh r hr with hs | hs
    · rcases splitSure_root hd e hs with h2 | h2
      · exact Or.inl h2.1
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (hs.imp_right (T.ops r))
    · rcases splitSure_root hd e hs with h2 | h2
      · exact Or.inl h2.2.1
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (hs.imp_right (T.ops r))

/-- **The walk of `+split` from `MI`** (track W28q: the shared part of `mi_split` and `os_split`): the
halves are made by `split-loop` rooted at the fresh hop `bo`, from a state where every entry of the tree
(and the root, at `bo`) meets the walk's clause. -/
theorem mi_splitIn {Γ : Type} {nex : NextL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} (hn : NoA nex.th)
    {s : GenSf Map} {x : Lazy S × Lazy S × Nat} {g' : Comp.Gen Map} (hd : s.g.drop = false)
    (e : splitL nex s.g = some (x, g')) (D : MI ((nex.goal, R, γ) :: Gs) s) :
    ∃ g1, x.2.2 = s.g.bo ∧ splitLoop nex.laz s.g.bo g1 = some ((x.1, x.2.1), g') ∧
      AllE (SplitQ s.soft g1) ((s.g.bo, nex.laz) :: entries nex.laz) := by
  have e0 := e
  unfold splitL at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  obtain ⟨⟨hh, tt⟩, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨rfl, hg1⟩ := emit_lab e1
  have d1 : g1.drop = false := by rw [hg1]; exact hd
  have T1 := tieGrow_emit _ s.g _ _ D.lab e1
  have L1 := (FreshNJ.emit' (by simp [getJmps]; exact hn) s.g _ _ D.lab e1).2.1
  refine ⟨g1, rfl, e2, AllE.cons.mpr ⟨⟨d1, L1, D.fresh (Nat.le_refl _) _⟩, fun p hp => ⟨d1, L1, ?_⟩⟩⟩
  have h := D.tree _ (List.mem_cons_self ..) p (by
    rw [show nex.goal = CGoalL.next nex.laz nex.th from rfl, elEs_nextF, fEs, List.flatMap_cons]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ hp))
  exact fun c hc hkin hh r hr => (h c hc hkin hh r hr).imp_right (Or.imp_right (T1.ops r))

/-- **`hsplit` of `kuStepsGS_of` at `MI`, from a state with no drop** (track W28m): the halves rooted at the
fresh hop `o` (`bo` before) meet the tree clause by the walk (`allE_walkLoop` at `walkKeeps_split`); the
riders move to `o`.  The field itself asks no drop: `MI` does not carry it (`DI` does, `D.rg.drop`). -/
theorem mi_split {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA nex.th)
    (s : GenSf Map) (x : Lazy S × Lazy S × Nat) (s' : GenSf Map) (hd : s.g.drop = false)
    (e : liftS (splitL nex) s = some (x, s')) (D : MI ((nex.goal, R, γ) :: Gs) s) (hlt : x.2.2 < s'.g.bo) :
    MI ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have F := (nc_splitL nex hn).fnj s.g x g' D.lab e'
  have T := (nc_splitL nex hn).tg s.g x g' D.lab e'
  obtain ⟨g1, hbo, e2, hin⟩ := mi_splitIn hn hd e' D
  rcases x with ⟨hh, tt, o⟩
  dsimp only at hbo e2 hlt ⊢
  subst hbo
  obtain ⟨-, A⟩ := allE_walkLoop walk2_split (walkKeeps_split s.soft) nex.laz s.g.bo _ _ (hh, tt) e2 hin
  have D' : MI ((nex.goal, R, γ) :: Gs) ⟨_, s.soft⟩ :=
    D.frame T F.2.1 F.1 fun e1 he1 p hp => Or.inl ⟨e1, he1, hp⟩
  have DL := MI.entLt (laz := nex.laz) (th := nex.th) D F.1
  have hK : WalkKeeps (Map := Map) (splitSure (S := S)) (fun _ _ => True) (fun _ k _ => k < g'.bo) :=
    ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ _ h => h, fun _ _ _ _ _ _ _ h => ⟨trivial, h, h⟩⟩
  obtain ⟨-, AL⟩ := allE_walkLoop walk2_split hK nex.laz s.g.bo g1 g' (hh, tt) e2
    (AllE.cons.mpr ⟨hlt, fun p hp => DL _ (List.mem_cons_self ..) p hp⟩)
  have hlab : ∀ p ∈ elEs ((CGoalL.next hh (jmp0 s.g.bo), tt :: R, γ) : GEl S Γ), p.1 < g'.bo := by
    intro p hp
    rw [elEs_nextF, fEs, List.flatMap_cons, List.flatMap_cons, ← List.append_assoc] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact AL p hp
    · obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp
      rcases List.mem_cons.mp hpl with rfl | hpe
      · exact hlt
      · exact DL l (List.mem_cons_of_mem _ hl) p hpe
  refine MI.top D' (fun p hp => ?_) hlab
  rw [elEs_nextF, fEs, List.flatMap_cons, List.flatMap_cons, ← List.append_assoc] at hp
  rcases List.mem_append.mp hp with hp | hp
  · exact (A p hp).2.2
  · obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp
    rcases List.mem_cons.mp hpl with rfl | hpe
    · exact D.fresh (Nat.le_refl _) _
    · exact D'.tree _ (List.mem_cons_self ..) p (by
        rw [show nex.goal = CGoalL.next nex.laz nex.th from rfl, elEs_nextF, fEs]
        exact List.mem_flatMap.mpr ⟨l, List.mem_cons_of_mem _ hl, List.mem_cons_of_mem _ hpe⟩)

/-! ## `+simple-next` (track W28m) -/

/-- **`hsimpleNext` of `kuStepsGS_of` at `MI`**: on `%next` nothing moves; on `%done` / `%pick` the new
goal's tree and the riders' roots sit at the fresh `o = bo`, where no moved entry is keyed (`klt`), and the
riders' entries are old. -/
theorem mi_simpleNext {Γ : Type} (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hg : GoalJ NoA goal) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LG goal s.g)
    (e : liftS (simpleNextL goal) s = some (x, s')) (D : MI ((goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarG goal)) : MI ((x.goal, R, γ) :: Gs) s' ∧
      (TieKeep s.g s'.g ∧ s'.soft = s.soft ∧ (goal = x.goal ∨ entries x.laz = [] ∧ x.th = jmp0 s.g.bo)) := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have F := (nc_simpleNextL goal hg).fnj s.g x g' D.lab e'
  have T := (nc_simpleNextL goal hg).tg s.g x g' D.lab e'
  have hx0 : goal = CGoalL.next x.laz x.th ∨
      x.th = jmp0 s.g.bo ∧ x.laz.fork = [] ∧ x.laz.bond = [] ∧ s.g.bo < g'.bo := by
    cases goal with
    | next laz th =>
      simp only [simpleNextL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact Or.inl rfl
    | done =>
      rw [simpleNextL_done, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact Or.inr ⟨rfl, rfl, rfl, Nat.lt_succ_self _⟩
    | pick z o =>
      rw [simpleNextL_pick, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact Or.inr ⟨rfl, rfl, rfl, Nat.lt_succ_self _⟩
  refine ⟨?_, T, rfl, hx0.imp (fun h => h) fun h =>
    ⟨by rw [entries_parts, h.2.1, h.2.2.1]; simp [bondEntries, forkEntries], h.1⟩⟩
  refine D.frame T F.2.1 F.1 fun e1 he1 p hp => ?_
  rcases List.mem_cons.mp he1 with rfl | he1
  · rcases hx0 with h0 | ⟨hth, hf, hb, hlt⟩
    · exact Or.inl ⟨_, List.mem_cons_self .., by rw [h0]; exact hp⟩
    · rw [show x.goal = CGoalL.next x.laz x.th from rfl, elEs_nextF, fEs, hth] at hp
      obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp
      rcases List.mem_cons.mp hpl with rfl | hpe
      · exact Or.inr ⟨hlt, Or.inr (D.fresh (Nat.le_refl _) _)⟩
      · rcases List.mem_cons.mp hl with rfl | hl
        · rw [entries_parts, hf, hb] at hpe; simp [bondEntries, forkEntries] at hpe
        · exact Or.inl ⟨_, List.mem_cons_self .., by
            unfold elEs; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_append_right _ hpe⟩)⟩
  · exact Or.inl ⟨e1, List.mem_cons_of_mem _ he1, hp⟩

/-! ## `+forl` (track W28m: the stack is kept) -/

/-- An emitted block is at `bo`, so the blocks stay below the new `bo`. -/
theorem labLt_emitted {g : Comp.Gen Map} (b : Blob) (L : LabLt g) : LabLt (g.emitted b) := by
  intro k b' hb
  simp only [Comp.Gen.emitted] at hb ⊢
  split at hb
  · exact Nat.lt_succ_of_lt (L k b' hb)
  · rw [HoonMap.get_put] at hb
    split at hb
    · rename_i h; rw [h]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (L k b' hb)

/-- **One emit keeps what `MI` reads of the state** (any blob: the hops of `+forl` pass arguments). -/
theorem tieKeep_emit_lab {b : Blob} {g g' : Comp.Gen Map} {o : Nat} (e : (emit b : CM Map Nat) g = some (o, g'))
    (L : LabLt g) : TieKeep g g' ∧ LabLt g' ∧ g.bo ≤ g'.bo := by
  obtain ⟨-, rfl⟩ := emit_lab e
  exact ⟨tieGrow_emit b g _ _ L e, labLt_emitted b L, Nat.le_succ _⟩

/-- **`+forl` emits three blocks**: what they keep (`TieKeep`), `LabLt`, `bo` up (track W28o: shared by
`mi_forl` and `os_forl`). -/
theorem forl_keep {r o : Nat} {g : Comp.Gen Map} {x : Nat × Nat} {g' : Comp.Gen Map}
    (e' : (Comp.forl r o : CM Map (Nat × Nat)) g = some (x, g')) (L : LabLt g) :
    TieKeep g g' ∧ LabLt g' ∧ g.bo ≤ g'.bo := by
  unfold Comp.forl at e'
  obtain ⟨r0, g1, e1, e'⟩ := bind_some e'
  obtain ⟨r1, g2, e2, e'⟩ := bind_some e'
  obtain ⟨a, g3, e3, e'⟩ := bind_some e'
  obtain ⟨b0, g4, e4, e'⟩ := bind_some e'
  obtain ⟨b1, g5, e5, e'⟩ := bind_some e'
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
  obtain ⟨-, rfl⟩ := e'
  rw [re_apply, Option.some.injEq, Prod.mk.injEq] at e1 e2
  obtain ⟨-, rfl⟩ := e1
  obtain ⟨-, rfl⟩ := e2
  obtain ⟨k3, l3, b3⟩ := tieKeep_emit_lab e3 (fun k b hb => L k b hb)
  obtain ⟨k4, l4, b4⟩ := tieKeep_emit_lab e4 l3
  obtain ⟨k5, l5, b5⟩ := tieKeep_emit_lab e5 l4
  have k0 : TieKeep g { g with re := g.re + 1 + 1 } := ⟨fun _ h => h, fun _ h => h⟩
  exact ⟨k0.trans (k3.trans (k4.trans k5)), l5, Nat.le_trans b3 (Nat.le_trans b4 b5)⟩

/-- **`hforl` of `kuStepsGS_of` at `MI`**: `+forl` emits three blocks and keeps the stack. -/
theorem mi_forl {Γ : Type} {r o : Nat} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    (hn : NoA th) {s : GenSf Map} {x : Nat × Nat} {s' : GenSf Map} (ho : ForlAt o th s.g)
    (e : liftS (Comp.forl r o : CM Map (Nat × Nat)) s = some (x, s')) (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s)
    (gx : GXl s.g.re [r]) : MI ((CGoalL.next laz th, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨k, l, b⟩ := forl_keep e' D.lab
  exact D.frame k l b fun e1 he1 p hp => Or.inl ⟨e1, he1, hp⟩

#check @must_state
#check @opDefd_front
#check @splitNeed_state
#check @splitLok_nil
#check @splitSure_drop
#check @splitSure_root
#check @splitSure_quiet
#check @mi_splitIn
#check @Quiet
#check @SplitK
#check @SplitQ
#check @walkKeeps_split
#check @mi_split
#print axioms mi_split
#check @mi_simpleNext
#print axioms mi_simpleNext
#check @labLt_emitted
#check @tieKeep_emit_lab
#check @forl_keep
#check @mi_forl
#print axioms mi_forl
#check @mi_pastFork
#print axioms mi_pastFork
#check @WrapKeep
#check @WrapKeep.refl
#check @ins_wrap
#check @mi_wrap
#check @mi_lazyBound
#check @mi_pastIf
#check @mi_past
#print axioms mi_past
#check @PRoot
#check @PRoot.nmem
#check @proot_fromPath
#check @needCut_proot
#check @SureRoot
#check @sureRoot_lzS
#check @lzS_quiet
#check @MeanSureAt
#check @leapKeeps_mean
#check @MI.top
#check @mi_leap
#print axioms mi_leap
#check @MeanTie.mono
#check @opDefd_lt
#check @tieKeep_insertHop
#check @MeanTreeAt
#check @MI
#check @MI.fresh
#check @MI.frame
#check @MI.ltAt
#check @MI.tgtLt
#check @MI.entLt
#check @elEs_nextLt
#check @emitTag_lt
#check @MI.subEl
#check @mi_hop
#check @mi_drop
#check @elEs_next
#check @treeEs_bunt
#check @gFam_MI
#check @mi_gen0
#check @mi_neutral
#check @mi_new
#check @mi_same
#print axioms gFam_MI
#print axioms mi_same
#print axioms tieKeep_insertHop

/-! ## The soft map grows by asks (track W28s) -/

/-- **The soft map grew by `+soft-ask` only** (track W28s): every entry of `sf` is one of `sf0` at the same
key with the same `kin`, head and need, and `sf0`'s `req` a part of its `req`.  `MI.tree`, `MI.klt` and
`OS` are monotone under it with `TieKeep` (a live key only becomes not live). -/
def SoftMono (sf0 sf : Map SoftCall) : Prop :=
  ∀ k c, HoonMap.get sf k = some c → ∃ c0, HoonMap.get sf0 k = some c0 ∧ c.kin = c0.kin ∧ c.head = c0.head ∧
    c.ned = c0.ned ∧ ∀ q ∈ c0.req, q ∈ c.req

theorem SoftMono.refl (sf : Map SoftCall) : SoftMono sf sf :=
  fun _ c h => ⟨c, h, rfl, rfl, rfl, fun _ hq => hq⟩

theorem SoftMono.of_eq {sf0 sf : Map SoftCall} (h : sf = sf0) : SoftMono sf0 sf := h ▸ SoftMono.refl sf

theorem SoftMono.trans {sf0 sf1 sf2 : Map SoftCall} (a : SoftMono sf0 sf1) (b : SoftMono sf1 sf2) :
    SoftMono sf0 sf2 := fun k c h => by
  obtain ⟨c1, h1, k1, e1, n1, r1⟩ := b k c h
  obtain ⟨c0, h0, k0, e0, n0, r0⟩ := a k c1 h1
  exact ⟨c0, h0, k1.trans k0, e1.trans e0, n1.trans n0, fun q hq => r1 q (r0 q hq)⟩

/-- **`+soft-ask`'s write** keeps `SoftMono`. -/
theorem SoftMono.ask {sf0 sf : Map SoftCall} {o : Nat} {c : SoftCall} {q : Nat × Need} (h : SoftMono sf0 sf)
    (hc : HoonMap.get sf o = some c) : SoftMono sf0 (HoonMap.put sf o { c with req := q :: c.req }) := by
  refine SoftMono.trans h fun k c' hk => ?_
  simp only [HoonMap.get_put] at hk
  split at hk
  · rename_i e
    cases hk
    have e' : k = o := by first | exact e | exact e.symm
    subst e'
    exact ⟨c, hc, rfl, rfl, rfl, fun q' hq' => List.mem_cons_of_mem _ hq'⟩
  · exact ⟨c', hk, rfl, rfl, rfl, fun _ h => h⟩

theorem reqRegsC_mono {c0 c : SoftCall} (h : ∀ q ∈ c0.req, q ∈ c.req) {r : Nat} (hr : r ∈ reqRegsC c0) :
    r ∈ reqRegsC c := by
  unfold reqRegsC at *
  obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
  exact List.mem_flatMap.mpr ⟨q, h q hq, hr⟩

/-- **The tree clause is monotone** under `SoftMono` and `TieKeep`. -/
theorem MeanSureAt.mono {g0 g : Comp.Gen Map} {sf0 sf : Map SoftCall} {k : Nat} {sur : Sure S}
    (h : MeanSureAt g0 sf0 k sur) (hm : SoftMono sf0 sf) (hk : TieKeep g0 g) : MeanSureAt g sf k sur := by
  intro c hc hkin hh r hr
  obtain ⟨c0, h0, ek, eh, en, er⟩ := hm k c hc
  rcases h c0 h0 (ek.symm.trans hkin) (fun e => hh (eh.trans e)) r (by rw [← en]; exact hr) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (reqRegsC_mono er h))
  · exact Or.inr (Or.inr (hk.ops r h))

/-- **`MI` after an ask** (track W28s): `+soft-ask`'s write `(src, N)` at an entry `c` keeps `MI` when the
source is not a register of `N` (`SrcOut`) and, at a `%mean` entry, each root of its need is in the new
need (not as the source), in its old `req` or defined, and the source is defined or a key of `cond`
(`MeanTie`: this is `MeanTieAsk`'s content at an ask that makes a `req` non-empty).  The rest of `MI` is
monotone (`MeanSureAt.mono`). -/
theorem MI.ask {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {o src : Nat} {N : Need} {c : SoftCall}
    (D : MI Gs s) (hc : HoonMap.get s.soft o = some c) (hout : src ∉ flattenNeed N)
    (htie : c.kin = 2 → (∀ r, NRoot c.ned r → r ∈ reqRegs src N ∨ r ∈ reqRegsC c ∨ OpDefd s.g.blocks r) ∧
      (OpDefd s.g.blocks src ∨ (HoonMap.get s.g.cond src).isSome = true)) :
    MI Gs ⟨s.g, HoonMap.put s.soft o { c with req := (src, N) :: c.req }⟩ where
  tie k c' hk hkin hr := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · cases hk
      obtain ⟨h1, h2⟩ := htie hkin
      refine ⟨fun r hr' => ?_, fun p hp => ?_⟩
      · rcases h1 r hr' with h | h | h
        · exact Or.inl (by unfold reqRegsC; exact List.mem_flatMap.mpr ⟨_, List.mem_cons_self .., h⟩)
        · exact Or.inl (reqRegsC_mono (fun q hq => List.mem_cons_of_mem _ hq) h)
        · exact Or.inr h
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact h2.imp_right Or.inl
        · exact (D.tie o c hc hkin (List.ne_nil_of_mem hp)).2 p hp
    · exact D.tie k c' hk hkin hr
  out k c' hk q hq := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · cases hk
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hout
      · exact D.out o c hc q hq
    · exact D.out k c' hk q hq
  tree e he p hp := (D.tree e he p hp).mono (SoftMono.ask (SoftMono.refl _) hc) (TieKeep.refl _)
  lab := D.lab
  klt k c' hk hh := by
    obtain ⟨c0, h0, -, eh, -, -⟩ := SoftMono.ask (q := (src, N)) (SoftMono.refl _) hc k c' hk
    exact D.klt k c0 h0 (fun e => hh (eh.trans e))
  elt := D.elt

#check @SoftMono
#check @SoftMono.refl
#check @SoftMono.of_eq
#check @SoftMono.trans
#check @SoftMono.ask
#check @reqRegsC_mono
#check @MeanSureAt.mono
#check @MI.ask

end Raw
end SkaModel
end Formalization
