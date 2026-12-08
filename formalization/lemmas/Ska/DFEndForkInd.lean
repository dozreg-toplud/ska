import lemmas.Ska.DFEndForkLoop
import lemmas.Ska.TieKeepFork

/-! # `DFG` through `+fork`'s loop: the induction (track O51q)

The steps of `+fork`'s loop are theorems at `DFG` and `DFSide` over any stack (`Ska/DFEndForkLoop.lean`,
`Ska/DFEndIsland.lean`).  Here they run over a GHOST stack `GS Base γ es = ghEl γ es :: Base`: one `%done`
element whose rider's bonds are the nodes `es` (each an entry's label and sure need, `ghN`), over the fixed
stack `Base`.  `DFG` reads the stack only through its trees and targets (`StackEq`), so only `TW es` matters
(`FI.congr`).

* `FI`: the loop's state invariant (`DFG`, `DFSide` at the ghost stack; `rc` undefined modulo `unproxy` and in no
  node; every original of `cond` `rc` or below `re0`; the nodes from `B0` on carry registers from `re0` on).
  `FC`: the constant facts (the base's trees, targets and the soft labels below `B0`; `rc` an orphan of the base).
* `FFr B0 L X g g'`: the frame of a stretch of the loop: blocks change only below `B0` (the entries), from `L` on
  or at `X`, and a changed block jumps from `L` on, into `X`, or along an old jump of a block below `B0`.  It is
  transitive (`FFr.trans`), and keeps the blocks and the isolation of a zone in `[B0, L)` off `X` (`FFr.get`,
  `FFr.iso`).
* The steps at `FI`: `fi_same` (`oo`, `+copy-tag`), `fi_proxy`, `fi_forkSure` (the node of the kids added),
  `fi_brz`, `fi_island` (the entry's node dropped). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The ghost stack -/

/-- The ghost nodes of entries: each entry's label and sure need, no subtree. -/
def ghN (es : List (Nat × Lazy S)) : List (Nat × Lazy S) := es.map fun e => (e.1, ofSure e.2.sure)

/-- The ghost element: a `%done` goal with one rider whose bonds are the nodes of `es`. -/
def ghEl {Γ : Type} (γ : Γ) (es : List (Nat × Lazy S)) : GEl S Γ := (CGoalL.done, [mk Sure.bunt [] (ghN es)], γ)

/-- The ghost stack. -/
abbrev GS {Γ : Type} (Base : List (GEl S Γ)) (γ : Γ) (es : List (Nat × Lazy S)) : List (GEl S Γ) := ghEl γ es :: Base

theorem bondEntries_ghN (es : List (Nat × Lazy S)) : bondEntries (ghN es) = ghN es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    show ((e.1, ofSure e.2.sure) :: entries (ofSure e.2.sure)) ++ bondEntries (ghN es) = _
    rw [entries_ofSure, ih]; rfl

theorem elEs_ghEl {Γ : Type} (γ : Γ) (es : List (Nat × Lazy S)) : elEs (ghEl γ es) = ghN es := by
  show [] ++ (([] : List (Nat × Lazy S)) ++ entries (mk Sure.bunt [] (ghN es)) ++ []) = _
  show [] ++ ([] ++ (bondEntries (ghN es) ++ forkEntries []) ++ []) = _
  rw [bondEntries_ghN]; simp [forkEntries]

theorem tw_ghN {es : List (Nat × Lazy S)} {x q : Nat} : TW (ghN es) x q ↔ TW es x q := by
  simp only [TW, ghN, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, h1, h2⟩; exact ⟨e, he, h1, h2⟩
  · rintro ⟨e, he, h1, h2⟩; exact ⟨_, ⟨e, he, rfl⟩, h1, h2⟩

theorem mem_elsV_GS {Γ : Type} {Base : List (GEl S Γ)} {γ : Γ} {es : List (Nat × Lazy S)} {x q : Nat} :
    q ∈ elsV (GS Base γ es) x ↔ TW es x q ∨ q ∈ elsV Base x := by
  rw [mem_elsV_cons, elEs_ghEl, tw_ghN]

theorem tgts_GS {Γ : Type} {Base : List (GEl S Γ)} {γ : Γ} {es : List (Nat × Lazy S)} {t : Nat} :
    (∃ e ∈ GS Base γ es, t ∈ gTgts e.1) ↔ (∃ e ∈ Base, t ∈ gTgts e.1) := by
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
  exact ⟨fun h => h.elim (fun h' => by simp [ghEl, gTgts] at h') id, Or.inr⟩

/-- Two ghost stacks whose nodes carry the same registers at every label. -/
theorem stackEq_GS {Γ : Type} {Base : List (GEl S Γ)} {γ : Γ} {es es' : List (Nat × Lazy S)}
    (h : ∀ x q, TW es x q ↔ TW es' x q) : StackEq (GS Base γ es) (GS Base γ es') where
  tw z r := by rw [mem_elsV_GS, mem_elsV_GS, h]
  tg t := by rw [tgts_GS, tgts_GS]

/-- The ghost element has no target, so the unmarked elements of a ghost stack are apart exactly when those of its
base are (track DF2). -/
theorem dfApart_GS {Γ : Type} [GMark Γ] {bl : Map Blob} {Base : List (GEl S Γ)} {γ : Γ} {es : List (Nat × Lazy S)} :
    DFApart bl (GS Base γ es) ↔ DFApart bl Base :=
  ⟨fun h => ⟨(List.pairwise_cons.mp h.1).2, (dfSelf_cons.mp h.2).2⟩, fun h => ⟨List.pairwise_cons.mpr
    ⟨fun a _ _ _ => ⟨fun _ x hx => by simp [ghEl, gTgts] at hx, fun _ _ _ t ht => by simp [ghEl, gTgts] at ht⟩, h.1⟩,
    dfSelf_cons.mpr ⟨fun _ x hx => by simp [ghEl, gTgts] at hx, h.2⟩⟩⟩

/-- The marks of a ghost stack do not depend on its nodes (track DF2). -/
theorem markSub_GS {Γ : Type} [GMark Γ] {Base : List (GEl S Γ)} {γ : Γ} (es es' : List (Nat × Lazy S)) :
    MarkSub (GS Base γ es) (GS Base γ es') where
  un e' he' t ht hu := by
    rcases List.mem_cons.mp he' with rfl | he'
    · simp [ghEl, gTgts] at ht
    · exact ⟨e', List.mem_cons_of_mem _ he', hu, ht⟩
  pe e he hp t ht := by
    rcases List.mem_cons.mp he with rfl | he
    · simp [ghEl, gTgts] at ht
    · exact ⟨e, List.mem_cons_of_mem _ he, hp, ht⟩
  top h _ he := by cases he; exact h (ghEl γ es) rfl
  held e' he' z hz := by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨ghEl γ es, List.mem_cons_self .., hz⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', hz⟩

/-- `MarkSub` into a ghost stack with an unmarked ghost. -/
theorem MarkSub.ghostR {Γ : Type} [GMark Γ] {Gs Base : List (GEl S Γ)} {γ : Γ} {es : List (Nat × Lazy S)}
    (h : MarkSub Gs Base) (hm : GMark.mark γ = false)
    (hh : ∀ z ∈ GMark.held γ, ∃ e ∈ Gs, z ∈ GMark.held e.2.2) : MarkSub Gs (GS Base γ es) where
  un e' he' t ht hu := by
    rcases List.mem_cons.mp he' with rfl | he'
    · simp [ghEl, gTgts] at ht
    · exact h.un e' he' t ht hu
  pe e he hp t ht := let ⟨e', he', h'⟩ := h.pe e he hp t ht; ⟨e', List.mem_cons_of_mem _ he', h'⟩
  top _ _ he := by cases he; exact hm
  held e' he' z hz := by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact hh z hz
    · exact h.held e' he' z hz

/-- `MarkSub` from a ghost stack to a stack with an unmarked top. -/
theorem MarkSub.ghostL {Γ : Type} [GMark Γ] {Gs' Base : List (GEl S Γ)} {γ : Γ} {es : List (Nat × Lazy S)}
    (h : MarkSub Base Gs') (ht : ∀ e, Gs'.head? = some e → UnM e) : MarkSub (GS Base γ es) Gs' where
  un e' he' t ht' hu := let ⟨e, he, h'⟩ := h.un e' he' t ht' hu; ⟨e, List.mem_cons_of_mem _ he, h'⟩
  pe e he hp t ht' := by
    rcases List.mem_cons.mp he with rfl | he
    · simp [ghEl, gTgts] at ht'
    · exact h.pe e he hp t ht'
  top _ := ht
  held e' he' z hz := let ⟨e, he, h'⟩ := h.held e' he' z hz; ⟨e, List.mem_cons_of_mem _ he, h'⟩

/-- The marks of a stack under two `%next` kids with no rider do not depend on the kids' trees. -/
theorem markSub_kids {Γ : Type} [GMark Γ] (l0 l1 l0' l1' : Lazy S) (j0 j1 : Jmp) (γ : Γ) (Rest : List (GEl S Γ)) :
    MarkSub ((CGoalL.next l0 j0, [], γ) :: (CGoalL.next l1 j1, [], γ) :: Rest)
      ((CGoalL.next l0' j0, [], γ) :: (CGoalL.next l1' j1, [], γ) :: Rest) where
  un e' he' t ht hu := by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., hu, ht⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hu, ht⟩
    · exact ⟨e', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'), hu, ht⟩
  pe e he hp t ht := by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, List.mem_cons_self .., And.intro hp.1 (Exists.intro _ (Exists.intro _ rfl)), ht⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), And.intro hp.1 (Exists.intro _ (Exists.intro _ rfl)), ht⟩
    · exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he), hp, ht⟩
  top h _ he := by cases he; exact h (CGoalL.next l0 j0, [], γ) rfl
  held e' he' z hz := by
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., hz⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hz⟩
    · exact ⟨e', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'), hz⟩

/-- A label no block jumps to is reached only from itself. -/
theorem rFrom_eq_of_nj {bl : Map Blob} {t z : Nat}
    (hn : ∀ k b (j : Jmp), HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there ≠ z) (h : RFrom bl t z) :
    t = z := by
  induction h with
  | refl => rfl
  | step hb hj _ ih => exact absurd (ih hn) (hn _ _ _ hb hj)

/-! ## The invariant and the frame -/

/-- **The constant facts of `+fork`'s loop**: the base's trees and targets and the soft labels below `B0`; `rc`
below `re0`, of no tree of the base and no req need. -/
structure FC {Γ : Type} (sf : Map SoftCall) (Base : List (GEl S Γ)) (rc B0 re0 : Nat) : Prop where
  rcre : rc < re0
  bv : ∀ x q, q ∈ elsV Base x → x < B0
  bt : ∀ e ∈ Base, ∀ t ∈ gTgts e.1, t < B0
  sB : ∀ o c, HoonMap.get sf o = some c → o < B0 ∧ c.head < B0 ∧ c.last < B0 ∧ c.plain < B0
  rcB : ∀ x, rc ∉ elsV Base x ∧ rc ∉ softV sf x

/-- **The state invariant of `+fork`'s loop** at the ghost nodes `es`: `DFG` and `DFSide` at the ghost stack;
`rc` undefined modulo `unproxy` and in no node; every original of `cond` is `rc` or below `re0`; a node from
`B0` on (a kid) carries registers from `re0` on. -/
structure FI {Γ : Type} [GMark Γ] (sf : Map SoftCall) (Base : List (GEl S Γ)) (γ : Γ) (rc B0 re0 : Nat)
    (es : List (Nat × Lazy S)) (g : Comp.Gen Map) : Prop where
  D : DFG (GS Base γ es) ⟨g, sf⟩
  St : DFSide (GS Base γ es) ⟨g, sf⟩
  B0bo : B0 ≤ g.bo
  re0re : re0 ≤ g.re
  rcD : ¬ Defd (unpM g) rc
  rcV : ∀ x, ¬ TW es x rc
  cd : ∀ r w l, HoonMap.get g.cond r = some (w, l) → w = rc ∨ w < re0
  hi : ∀ x q, B0 ≤ x → TW es x q → re0 ≤ q

/-- `FI` at nodes with the same registers at every label. -/
theorem FI.congr {Γ : Type} [GMark Γ] {sf : Map SoftCall} {Base : List (GEl S Γ)} {γ : Γ} {rc B0 re0 : Nat}
    {es es' : List (Nat × Lazy S)} {g : Comp.Gen Map} (F : FI sf Base γ rc B0 re0 es g)
    (h : ∀ x q, TW es x q ↔ TW es' x q) : FI sf Base γ rc B0 re0 es' g where
  D := F.D.congr (stackEq_GS h) (markSub_GS _ _) (dfApart_GS.mpr (dfApart_GS.mp F.D.apart))
  St := F.St.congr (stackEq_GS h)
  B0bo := F.B0bo
  re0re := F.re0re
  rcD := F.rcD
  rcV x hx := F.rcV x ((h x rc).mpr hx)
  cd := F.cd
  hi x q hx hq := F.hi x q hx ((h x q).mpr hq)

/-- Isolation of a zone `Z` in blocks `bl`: a jump is into `Z` exactly when it is from `Z`. -/
def Iso (Z : Nat → Prop) (bl : Map Blob) : Prop :=
  ∀ k b (j : Jmp), HoonMap.get bl k = some b → j ∈ getJmps b.fin → (Z k ↔ Z j.there)

/-- **The frame of a stretch of `+fork`'s loop**: `bo` and `re` up; a block changes only below `B0` (an entry),
from `L` on, or at `X`; a changed block jumps from `L` on, into `X`, or along an old jump of a block below `B0`. -/
structure FFr (B0 L : Nat) (X : Nat → Prop) (g g' : Comp.Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  re : g.re ≤ g'.re
  lab : ∀ k, HoonMap.get g'.blocks k ≠ HoonMap.get g.blocks k → k < B0 ∨ L ≤ k ∨ X k
  jmp : ∀ k b (j : Jmp), HoonMap.get g'.blocks k = some b → HoonMap.get g.blocks k ≠ some b → j ∈ getJmps b.fin →
    L ≤ j.there ∨ X j.there ∨ ∃ k' b', k' < B0 ∧ HoonMap.get g.blocks k' = some b' ∧ j ∈ getJmps b'.fin

namespace FFr
variable {B0 L L' : Nat} {X X' : Nat → Prop} {g g1 g2 : Comp.Gen Map}

theorem same (hb : g1.blocks = g.blocks) (hbo : g.bo ≤ g1.bo) (hre : g.re ≤ g1.re) : FFr B0 L X g g1 :=
  ⟨hbo, hre, fun k h => absurd (by rw [hb]) h, fun k b j hb' hn => absurd (by rw [← hb]; exact hb') hn⟩

theorem trans (h1 : FFr B0 L X g g1) (h2 : FFr B0 L X g1 g2) : FFr B0 L X g g2 where
  bo := Nat.le_trans h1.bo h2.bo
  re := Nat.le_trans h1.re h2.re
  lab k hk := by
    by_cases e : HoonMap.get g2.blocks k = HoonMap.get g1.blocks k
    · exact h1.lab k (by rw [← e]; exact hk)
    · exact h2.lab k e
  jmp k b j hb hn hj := by
    by_cases e : HoonMap.get g1.blocks k = some b
    · exact h1.jmp k b j e hn hj
    · rcases h2.jmp k b j hb e hj with h | h | ⟨k', b', hk', hb', hj'⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases e' : HoonMap.get g.blocks k' = some b'
        · exact Or.inr (Or.inr ⟨k', b', hk', e', hj'⟩)
        · exact h1.jmp k' b' j hb' e' hj'

theorem mono (h : FFr B0 L X g g1) (hL : L' ≤ L) (hX : ∀ x, X x → L' ≤ x ∨ X' x) : FFr B0 L' X' g g1 where
  bo := h.bo
  re := h.re
  lab k hk := by
    rcases h.lab k hk with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Nat.le_trans hL h1))
    · exact Or.inr (hX k h1)
  jmp k b j hb hn hj := by
    rcases h.jmp k b j hb hn hj with h1 | h1 | h1
    · exact Or.inl (Nat.le_trans hL h1)
    · exact (hX _ h1).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr h1)

/-- The block at a label of `[B0, L)` off `X` is kept. -/
theorem get (h : FFr B0 L X g g1) {x : Nat} (h1 : B0 ≤ x) (h2 : x < L) (h3 : ¬ X x) :
    HoonMap.get g1.blocks x = HoonMap.get g.blocks x :=
  Classical.byContradiction fun hn => by
    rcases h.lab x hn with h4 | h4 | h4
    · omega
    · omega
    · exact h3 h4

/-- A zone in `[B0, L)` off `X` stays isolated. -/
theorem iso (h : FFr B0 L X g g1) {Z : Nat → Prop} (hZ : ∀ x, Z x → B0 ≤ x ∧ x < L ∧ ¬ X x)
    (hi : Iso Z g.blocks) : Iso Z g1.blocks := fun k b j hb hj => by
  by_cases e : HoonMap.get g.blocks k = some b
  · exact hi k b j e hj
  · have nk : ¬ Z k := fun hz => by
      obtain ⟨a1, a2, a3⟩ := hZ k hz
      rcases h.lab k (by rw [hb]; exact fun h' => e h'.symm) with h4 | h4 | h4
      · omega
      · omega
      · exact a3 h4
    have nj : ¬ Z j.there := fun hz => by
      obtain ⟨a1, a2, a3⟩ := hZ _ hz
      rcases h.jmp k b j hb e hj with h4 | h4 | ⟨k', b', hk', hb', hj'⟩
      · omega
      · exact a3 h4
      · have := (hi k' b' j hb' hj').mpr hz
        obtain ⟨a4, -, -⟩ := hZ k' this
        omega
    exact iff_of_false nk nj

end FFr

/-- `rc` stays undefined modulo `unproxy` where every definition of the new blocks with original `rc` is one of
the old blocks'. -/
theorem notDefd_of {g g' : Comp.Gen Map} {r : Nat} (h : ¬ Defd (unpM g) r)
    (hn : ∀ o b d, HoonMap.get g'.blocks o = some b → d ∈ blockDefs b → unproxy g'.cond d = r → Defd (unpM g) r) :
    ¬ Defd (unpM g') r := fun hd => by
  obtain ⟨o, b, hb1, hm⟩ := defd_iff.mp hd
  simp only [unpM, get_mapVals] at hb1
  obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
  rw [blockDefs_renBlob] at hm
  obtain ⟨d, hd, hdu⟩ := List.mem_map.mp hm
  exact h (hn o b0 d hb0 hd hdu)

theorem liftS_mk {α : Type} {m : CM Map α} {g g' : Comp.Gen Map} {a : α} (sf : Map SoftCall)
    (h : m g = some (a, g')) : liftS m (⟨g, sf⟩ : GenSf Map) = some (a, ⟨g', sf⟩) := by
  simp [liftS, h]

/-! ## The steps at `FI` -/

section Steps
variable {Γ : Type} [GMark Γ] {sf : Map SoftCall} {Base : List (GEl S Γ)} {γ : Γ} {rc B0 re0 : Nat}
  {es : List (Nat × Lazy S)}

/-- **`oo`, `+copy-tag`**: only `bo` (and the tags) change. -/
theorem fi_same {g g' : Comp.Gen Map} (F : FI sf Base γ rc B0 re0 es g) (hb : g'.blocks = g.blocks)
    (hc : g'.cond = g.cond) (hr : g'.re = g.re) (hd : g'.drop = g.drop) (hbo : g.bo ≤ g'.bo) :
    FI sf Base γ rc B0 re0 es g' := by
  obtain ⟨D, St⟩ := dfGS_bo (s := ⟨g, sf⟩) (s' := ⟨g', sf⟩) F.D F.St rfl hb hc hr hd hbo
  have hu : unpM g' = unpM g := by simp only [unpM, hb, hc]
  exact ⟨D, St, Nat.le_trans F.B0bo hbo, by rw [hr]; exact F.re0re, by rw [hu]; exact F.rcD, F.rcV,
    fun r w l h => F.cd r w l (by rw [← hc]; exact h), F.hi⟩

/-- **`+proxy rc a`** at `FI`: a new key `py = re` with original `rc`. -/
theorem fi_proxy [MapKeys Map] {g g' : Comp.Gen Map} {a py : Nat} (C : FC sf Base rc B0 re0)
    (F : FI sf Base γ rc B0 re0 es g) (e : (proxy rc a : CM Map Nat) g = some (py, g')) :
    FI sf Base γ rc B0 re0 es g' ∧ py = g.re ∧ g'.re = g.re + 1 ∧ g'.blocks = g.blocks ∧ g'.bo = g.bo ∧
      (∃ tag, HoonMap.get g'.cond py = some (rc, tag)) ∧ ∀ k, k ≠ py → HoonMap.get g'.cond k = HoonMap.get g.cond k := by
  obtain ⟨D, St, hp, hre, hbl, hbo, -, hpy, hcd⟩ :=
    dfGS_proxy (liftS_mk sf e) F.D F.St (Nat.lt_of_lt_of_le C.rcre F.re0re)
  dsimp only at hp hre hbl hbo hpy hcd
  subst hp
  refine ⟨⟨D, St, by rw [hbo]; exact F.B0bo, by rw [hre]; exact Nat.le_succ_of_le F.re0re, ?_, F.rcV, ?_, F.hi⟩,
    rfl, hre, hbl, hbo, hpy, hcd⟩
  · refine notDefd_of F.rcD fun o b d hb hd hu => ?_
    rw [hbl] at hb
    have hdl : d < g.re := F.St.ment o b d hb (Or.inr (mem_blockDefs_post.mpr (Or.inl hd)))
    rw [unproxy_of_get (hcd d (Nat.ne_of_lt hdl))] at hu
    exact hu ▸ defd_unpM_of (defd_iff.mpr ⟨o, b, hb, hd⟩)
  · intro r w l h
    by_cases hr : r = g.re
    · subst hr; obtain ⟨tag, ht⟩ := hpy; rw [ht] at h; cases h; exact Or.inl rfl
    · rw [hcd r hr] at h; exact F.cd r w l h

theorem FC.tgt {g : Comp.Gen Map} (C : FC sf Base rc B0 re0) {e : GEl S Γ} (he : e ∈ GS Base γ es) {t : Nat}
    (ht : t ∈ gTgts e.1) : t < B0 := by
  obtain ⟨e', he', ht'⟩ := tgts_GS.mp ⟨e, he, ht⟩
  exact C.bt e' he' t ht'

/-- **The nested `+fork-sure sur o o0 o1`** at `FI`, at labels `o0`, `o1`, `o` reserved (empty, from `B0` on, below
`bo`, jumped to by no block): the kids' nodes join the ghost; the zone `o0, o1, bo, o` is isolated after it. -/
theorem fi_forkSure [MapKeys Map] {g g' : Comp.Gen Map} {sur : Sure S} {o o0 o1 : Nat} {p : Sure S × Sure S}
    (C : FC sf Base rc B0 re0) (F : FI sf Base γ rc B0 re0 es g)
    (hP : ∀ q ∈ flattenNeed sur.ned, ∃ x, TW es x q)
    (hb : ∀ x, x = o0 ∨ x = o1 ∨ x = o → HoonMap.get g.blocks x = Option.none ∧ B0 ≤ x ∧ x < g.bo)
    (hnj : ∀ k b (j : Jmp), HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin →
      j.there ≠ o0 ∧ j.there ≠ o1 ∧ j.there ≠ o)
    (e : (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g = some (p, g')) :
    FI sf Base γ rc B0 re0 ((o0, ofSure p.1) :: (o1, ofSure p.2) :: es) g' ∧
      g'.bo = g.bo + 1 ∧ g'.cond = g.cond ∧
      g'.blocks = fsBlocks g.blocks g.bo o o0 o1 (flattenNeed sur.ned) (flattenNeed p.1.ned) (flattenNeed p.2.ned) ∧
      Iso (fun x => x = o0 ∨ x = o1 ∨ x = g.bo ∨ x = o) g'.blocks ∧
      FFr B0 g.bo (fun x => x = o0 ∨ x = o1 ∨ x = o) g g' := by
  have hnU : ∀ x, x < B0 → x ≠ o0 ∧ x ≠ o1 ∧ x ≠ o := fun x hx => by
    have a0 := (hb o0 (Or.inl rfl)).2.1
    have a1 := (hb o1 (Or.inr (Or.inl rfl))).2.1
    have a2 := (hb o (Or.inr (Or.inr rfl))).2.1
    exact ⟨by omega, by omega, by omega⟩
  obtain ⟨D, St, hfr, hre, hbo, hcd, -, hbl, hiso⟩ :=
    dfGS_forkSureAt (Gs := GS Base γ es) (Gs' := GS Base γ ((o0, ofSure p.1) :: (o1, ofSure p.2) :: es))
      (liftS_mk sf e) F.D F.St (fun x hx => ⟨(hb x hx).1, (hb x hx).2.2⟩) hnj
      (fun e he t ht => hnU t (C.tgt (g := g) he ht))
      (fun q c hc x hx => by
        obtain ⟨b1, b2, b3, b4⟩ := C.sB q c hc
        rcases hx with rfl | rfl | rfl | rfl
        · exact hnU _ b1
        · exact hnU _ b2
        · exact hnU _ b3
        · exact hnU _ b4)
      (fun q hq => let ⟨x, hx⟩ := hP q hq; ⟨x, mem_elsV_GS.mpr (Or.inl hx)⟩)
      (fun t => by rw [tgts_GS, tgts_GS])
      (fun x q h => by
        rcases mem_elsV_GS.mp h with h | h
        · rcases tw_cons.mp h with ⟨h1, h2⟩ | h
          · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
          · rcases tw_cons.mp h with ⟨h1, h2⟩ | h
            · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
            · exact Or.inl (mem_elsV_GS.mpr (Or.inl h))
        · exact Or.inl (mem_elsV_GS.mpr (Or.inr h)))
      (fun x q _ _ _ _ h => by
        rcases mem_elsV_GS.mp h with h | h
        · exact mem_elsV_GS.mpr (Or.inl (tw_cons.mpr (Or.inr (tw_cons.mpr (Or.inr h)))))
        · exact mem_elsV_GS.mpr (Or.inr h))
      (markSub_GS _ _) (dfApart_GS.mpr (dfApart_GS.mp F.D.apart))
  dsimp only at hfr hre hbo hcd hbl hiso
  have hrcg : rc < g.re := Nat.lt_of_lt_of_le C.rcre F.re0re
  refine ⟨⟨D, St, by rw [hbo]; exact Nat.le_succ_of_le F.B0bo, Nat.le_trans F.re0re hre, ?_, ?_, ?_, ?_⟩,
    hbo, hcd, hbl, hiso, ⟨by rw [hbo]; exact Nat.le_succ _, hre, ?_, ?_⟩⟩
  · refine notDefd_of F.rcD fun k b d hb' hd hu => ?_
    rw [hbl] at hb'
    simp only [fsBlocks] at hb'
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · simp [blockDefs] at hd
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · simp [blockDefs] at hd
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · simp only [blockDefs, List.filterMap_nil, List.append_nil] at hd
      obtain ⟨x, hx⟩ := hP d hd
      have h1 : unproxy g.cond d = d := F.D.unp d (Or.inr ⟨x, Or.inl (mem_elsV_GS.mpr (Or.inl hx))⟩)
      rw [hcd, h1] at hu
      subst hu
      exact absurd hx (F.rcV x)
    · rw [hcd] at hu
      exact hu ▸ defd_unpM_of (defd_iff.mpr ⟨k, b, hb', hd⟩)
  · intro x h
    rcases tw_cons.mp h with ⟨-, h⟩ | h
    · have := (hfr rc (Or.inl h)).1; omega
    rcases tw_cons.mp h with ⟨-, h⟩ | h
    · have := (hfr rc (Or.inr h)).1; omega
    · exact F.rcV x h
  · intro r w l h; rw [hcd] at h; exact F.cd r w l h
  · intro x q hx h
    rcases tw_cons.mp h with ⟨-, h⟩ | h
    · have := (hfr q (Or.inl h)).1; have := F.re0re; omega
    rcases tw_cons.mp h with ⟨-, h⟩ | h
    · have := (hfr q (Or.inr h)).1; have := F.re0re; omega
    · exact F.hi x q hx h
  · intro k hk
    rw [hbl] at hk
    simp only [fsBlocks] at hk
    by_cases h1 : k = o1
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    by_cases h2 : k = o0
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : k = g.bo
    · exact Or.inr (Or.inl (Nat.le_of_eq h3.symm))
    · rw [get_put_ne h1, get_put_ne h2, get_put_ne h3] at hk; exact absurd rfl hk
  · intro k b j hb' hn hj
    rw [hbl] at hb'
    simp only [fsBlocks] at hb'
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inl (Nat.le_refl _)
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inl (Nat.le_refl _)
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
    · exact absurd hb' hn

/-- **The island's `%brz`** at `FI`: into the isolated zone `k0, k1, bj, o2` (from `B0` on, below `bo`); the island
`PC i1 k0 k1 bj o2` is isolated after it. -/
theorem fi_brz [MapKeys Map] {g g' : Comp.Gen Map} {py k0 k1 bj o2 i1 : Nat}
    (C : FC sf Base rc B0 re0) (F : FI sf Base γ rc B0 re0 es g)
    (hZ : Iso (fun x => x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2) g.blocks)
    (hZb : ∀ x, x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2 → B0 ≤ x ∧ x < g.bo) (hpy : py < g.re)
    (e : (emit ⟨[], [], Termin.brz py (jmp0 k0) (jmp0 k1)⟩ : CM Map Nat) g = some (i1, g')) :
    FI sf Base γ rc B0 re0 es g' ∧ i1 = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.re = g.re ∧ g'.cond = g.cond ∧
      g'.blocks = HoonMap.put g.blocks g.bo ⟨[], [], Termin.brz py (jmp0 k0) (jmp0 k1)⟩ ∧
      Iso (PC i1 k0 k1 bj o2) g'.blocks ∧ FFr B0 g.bo (fun x => x = k0 ∨ x = k1) g g' := by
  have nZ : ∀ x, x < B0 → ¬ (x = k0 ∨ x = k1 ∨ x = bj ∨ x = o2) := fun x hx hz => by
    have := (hZb x hz).1; omega
  obtain ⟨D, St, hi1, hbo, hre, hcd, -, hbl, hiso⟩ := dfGS_brz (liftS_mk sf e) F.D F.St hZ
    (fun x hx => (hZb x hx).2) (fun e he t ht => nZ t (C.tgt (g := g) he ht))
    (fun q c hc x hx => by
      obtain ⟨b1, b2, b3, b4⟩ := C.sB q c hc
      rcases hx with rfl | rfl | rfl | rfl
      · exact nZ _ b1
      · exact nZ _ b2
      · exact nZ _ b3
      · exact nZ _ b4) hpy
  dsimp only at hi1 hbo hre hcd hbl hiso
  refine ⟨⟨D, St, by rw [hbo]; exact Nat.le_succ_of_le F.B0bo, by rw [hre]; exact F.re0re, ?_, F.rcV, ?_, F.hi⟩,
    hi1, hbo, hre, hcd, hbl, hiso, ⟨by rw [hbo]; exact Nat.le_succ _, by rw [hre]; exact Nat.le_refl _, ?_, ?_⟩⟩
  · refine notDefd_of F.rcD fun k b d hb' hd hu => ?_
    rw [hbl] at hb'
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · simp [blockDefs] at hd
    · rw [hcd] at hu
      exact hu ▸ defd_unpM_of (defd_iff.mpr ⟨k, b, hb', hd⟩)
  · intro r w l h; rw [hcd] at h; exact F.cd r w l h
  · intro k hk
    rw [hbl] at hk
    by_cases h3 : k = g.bo
    · exact Or.inr (Or.inl (Nat.le_of_eq h3.symm))
    · rw [get_put_ne h3] at hk; exact absurd rfl hk
  · intro k b j hb' hn hj
    rw [hbl] at hb'
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr rfl))
    · exact absurd hb' hn

/-- **`+insert-hop a i1 o2`** at `FI`: the island in place (`dfGS_island`), the entry's node `(a, y)` dropped from
the ghost.  `a` is an entry below `B0`, no soft head and no soft `last` (O51o's run fact); the kids' registers are
nodes at `k0`, `k1`; no node at `i1`, `bj`, `o2`; `py` a key with original `rc`. -/
theorem fi_island [MapKeys Map] {g g' : Comp.Gen Map} {a i1 k0 k1 bj o2 py : Nat} {y : Lazy S} {A0 A1 : List Nat}
    {u : Unit} (C : FC sf Base rc B0 re0) (F : FI sf Base γ rc B0 re0 ((a, y) :: es) g)
    (haB : a < B0) (hok : ∀ o c, HoonMap.get sf o = some c → c.head ≠ a ∧ c.last ≠ a)
    (hi1 : HoonMap.get g.blocks i1 = some ⟨[], [], Termin.brz py (jmp0 k0) (jmp0 k1)⟩)
    (hk0 : HoonMap.get g.blocks k0 = some ⟨[], [], Termin.hop ⟨A0.map some, bj⟩⟩)
    (hk1 : HoonMap.get g.blocks k1 = some ⟨[], [], Termin.hop ⟨A1.map some, bj⟩⟩)
    (hbj : HoonMap.get g.blocks bj = some ⟨flattenNeed y.sure.ned, [], Termin.hop (jmp0 o2)⟩)
    (ho2 : HoonMap.get g.blocks o2 = Option.none) (ho2L : o2 < g.bo)
    (hbw : Iso (PC i1 k0 k1 bj o2) g.blocks) (hB : ∀ x, PC i1 k0 k1 bj o2 x → B0 ≤ x)
    (hA0 : ∀ q ∈ A0, TW es k0 q) (hA1 : ∀ q ∈ A1, TW es k1 q)
    (hni : ∀ q, ¬ TW es i1 q ∧ ¬ TW es bj q ∧ ¬ TW es o2 q)
    (hpy : ∃ tag, HoonMap.get g.cond py = some (rc, tag))
    (e : (insertHop a i1 o2 : CM Map Unit) g = some (u, g')) :
    FI sf Base γ rc B0 re0 es g' ∧ g'.bo = g.bo ∧ g'.re = g.re ∧ g'.cond = g.cond ∧
      FFr B0 g.bo (fun x => x = o2 ∨ x = i1) g g' := by
  have nB : ∀ x, x < B0 → ¬ PC i1 k0 k1 bj o2 x := fun x hx h => by have := hB x h; omega
  have hk0B : B0 ≤ k0 := hB k0 (Or.inl (Or.inl rfl))
  have hk1B : B0 ≤ k1 := hB k1 (Or.inl (Or.inr (Or.inl rfl)))
  have hrcV' : ∀ x, rc ∉ elsV (GS Base γ ((a, y) :: es)) x := fun x h =>
    (mem_elsV_GS.mp h).elim (F.rcV x) (C.rcB x).1
  obtain ⟨tag, hpyc⟩ := hpy
  have hup : unproxy g.cond py = rc := by simp only [unproxy, hpyc]
  have nE : ∀ x q, B0 ≤ x → q ∉ elsV (GS Base γ ((a, y) :: es)) x → ¬ TW es x q := fun x q hx h h' =>
    h (mem_elsV_GS.mpr (Or.inl (tw_cons.mpr (Or.inr h'))))
  have hD := dfGS_island (B0 := B0) (Gs' := GS Base γ es) (liftS_mk sf e) F.D F.St hi1 hk0 hk1 hbj ho2 ho2L
    (fun k b j hb hj hp => (hbw k b j hb hj).mpr hp) hB haB
    (fun o c hc => let ⟨b1, b2, b3, b4⟩ := C.sB o c hc; ⟨b1, b2, b3, b4, (hok o c hc).1, (hok o c hc).2⟩)
    (fun e he t ht => C.tgt (g := g) he ht) (fun t => by rw [tgts_GS, tgts_GS])
    (fun x q hx => by
      rw [mem_elsV_GS, mem_elsV_GS, tw_cons]
      exact ⟨fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr,
        fun h => h.elim (fun h => h.elim (fun h => absurd h.1 (Ne.symm hx)) Or.inl) Or.inr⟩)
    (fun q => by
      rw [mem_elsV_GS, mem_elsV_GS, tw_cons]
      exact ⟨fun h => h.elim (fun h => h.elim (fun h => Or.inr h.2) (fun h => Or.inl (Or.inl h)))
          (fun h => Or.inl (Or.inr h)),
        fun h => h.elim (fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr) (fun h => Or.inl (Or.inl ⟨rfl, h⟩))⟩)
    (fun q hq => mem_elsV_GS.mpr (Or.inl (tw_cons.mpr (Or.inr (hA0 q hq)))))
    (fun q hq => mem_elsV_GS.mpr (Or.inl (tw_cons.mpr (Or.inr (hA1 q hq)))))
    (fun q => by
      have nx : ∀ x, PC i1 k0 k1 bj o2 x → ¬ TW es x q → q ∉ elsV (GS Base γ ((a, y) :: es)) x := fun x hx hn h => by
        rcases mem_elsV_GS.mp h with h | h
        · rcases tw_cons.mp h with ⟨h1, -⟩ | h
          · exact nB a haB (by have h1' : a = x := h1; rw [h1']; exact hx)
          · exact hn h
        · have := C.bv x q h; have := hB x hx; omega
      exact ⟨nx i1 (Or.inr rfl) (hni q).1, nx bj (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) (hni q).2.1,
        nx o2 (Or.inl (Or.inr (Or.inr (Or.inr rfl)))) (hni q).2.2⟩)
    (fun r w l h => by
      have nk : ∀ x, B0 ≤ x → w ∉ elsV (GS Base γ ((a, y) :: es)) x := fun x hx hw => by
        rcases F.cd r w l h with rfl | hw0
        · exact hrcV' x hw
        · rcases mem_elsV_GS.mp hw with hw | hw
          · have := F.hi x w hx hw; omega
          · have := C.bv x w hw; omega
      exact ⟨nk k0 hk0B, nk k1 hk1B⟩)
    (by
      rw [hup]
      exact ⟨Nat.lt_of_lt_of_le C.rcre F.re0re, F.rcD, fun x =>
        ⟨fun h => (mem_elsV_GS.mp h).elim (fun h => F.rcV x (tw_cons.mpr (Or.inr h))) (C.rcB x).1, (C.rcB x).2⟩⟩)
    (markSub_GS _ _) (dfApart_GS.mpr (dfApart_GS.mp F.D.apart))
  obtain ⟨D, St⟩ := hD
  obtain ⟨b, t, hb, hf, hpar, hg'⟩ := insertHop_gen F.St.drop e
  have hre' : g'.re = g.re := by subst hg'; rfl
  have hcd' : g'.cond = g.cond := by subst hg'; rfl
  have hbo' : g'.bo = g.bo := by subst hg'; rfl
  have hbl' : g'.blocks = HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
      ⟨[], [], Termin.hop ⟨[], i1⟩⟩ := by subst hg'; rw [← hpar]
  refine ⟨⟨D, St, by rw [hbo']; exact F.B0bo, by rw [hre']; exact F.re0re, ?_,
    fun x h => F.rcV x (tw_cons.mpr (Or.inr h)), by rw [hcd']; exact F.cd,
    fun x q hx h => F.hi x q hx (tw_cons.mpr (Or.inr h))⟩, hbo', hre', hcd',
    ⟨by rw [hbo']; exact Nat.le_refl _, by rw [hre']; exact Nat.le_refl _, ?_, ?_⟩⟩
  · refine notDefd_of F.rcD fun k b' d hb' hd hu => ?_
    rw [hbl'] at hb'
    rw [hcd'] at hu
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · simp [blockDefs] at hd
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · have hd' : d ∈ blockDefs b := mem_blockDefs.mpr (Or.inr (mem_blockDefs.mp hd |>.elim
        (fun h => absurd h List.not_mem_nil) id))
      exact hu ▸ defd_unpM_of (defd_iff.mpr ⟨a, b, hb, hd'⟩)
    · exact hu ▸ defd_unpM_of (defd_iff.mpr ⟨k, b', hb', hd⟩)
  · intro k hk
    rw [hbl'] at hk
    by_cases h1 : k = a
    · exact Or.inl (h1 ▸ haB)
    by_cases h2 : k = o2
    · exact Or.inr (Or.inr (Or.inl h2))
    · rw [get_put_ne h1, get_put_ne h2] at hk; exact absurd rfl hk
  · intro k b' j hb' hn hj
    rw [hbl'] at hb'
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inr (Or.inl (Or.inr rfl))
    rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
    · exact Or.inr (Or.inr ⟨a, b, haB, hb, hj⟩)
    · exact absurd hb' hn

end Steps

/-! ## The loop: one induction over `forkLoop`, `forkForks`, `forkBonds` -/

theorem oo_full {g g' : Comp.Gen Map} {a : Nat} (e : (oo : CM Map Nat) g = some (a, g')) :
    a = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.blocks = g.blocks ∧ g'.cond = g.cond ∧ g'.re = g.re ∧ g'.drop = g.drop := by
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem copyTag_full {frm : Nat} {tos : List Nat} {g g' : Comp.Gen Map} {u : Unit}
    (e : (copyTag frm tos : CM Map Unit) g = some (u, g')) :
    g'.bo = g.bo ∧ g'.blocks = g.blocks ∧ g'.cond = g.cond ∧ g'.re = g.re ∧ g'.drop = g.drop := by
  unfold copyTag at e
  split at e
  · cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every label at which the nodes `es` carry a register satisfies `P`. -/
def TWL (P : Nat → Prop) (es : List (Nat × Lazy S)) : Prop := ∀ x q, TW es x q → P x

namespace TWL
variable {P P' : Nat → Prop} {a b es : List (Nat × Lazy S)}

theorem append (ha : TWL P a) (hb : TWL P b) : TWL P (a ++ b) := fun x q h =>
  (tw_append.mp h).elim (ha x q) (hb x q)

theorem cons {e : Nat × Lazy S} (he : P e.1) (h : TWL P es) : TWL P (e :: es) := fun x q h' =>
  (tw_cons.mp h').elim (fun ⟨h1, _⟩ => h1 ▸ he) (h x q)

theorem ofMem (h : ∀ e ∈ es, P e.1) : TWL P es := fun x q ⟨e, he, h1, _⟩ => h1 ▸ h e he

theorem mono (h : TWL P es) (hP : ∀ x, P x → P' x) : TWL P' es := fun x q h' => hP x (h x q h')

theorem sub (h : TWL P b) (hs : ∀ x q, TW a x q → TW b x q) : TWL P a := fun x q h' => h x q (hs x q h')

end TWL

/-- The nodes carry no register from `bo` on (`DFSide.vbo`). -/
theorem FI.twl {Γ : Type} [GMark Γ] {sf : Map SoftCall} {Base : List (GEl S Γ)} {γ : Γ} {rc B0 re0 : Nat}
    {es : List (Nat × Lazy S)} {g : Comp.Gen Map} (F : FI sf Base γ rc B0 re0 es g) : TWL (· < g.bo) es :=
  fun x q h => Nat.lt_of_not_le fun hx => (F.St.vbo x q hx).2 (mem_elsV_GS.mpr (Or.inl h))

/-- A label in `[?, L)` off `X` that no old block jumps to is jumped to by no new block. -/
theorem FFr.nj {B0 L : Nat} {X : Nat → Prop} {g g1 : Comp.Gen Map} (h : FFr B0 L X g g1) {r : Nat}
    (hold : ∀ k b (j : Jmp), HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin → j.there ≠ r)
    (hr : r < L) (hX : ¬ X r) :
    ∀ k b (j : Jmp), HoonMap.get g1.blocks k = some b → j ∈ getJmps b.fin → j.there ≠ r := fun k b j hb hj he => by
  by_cases e : HoonMap.get g.blocks k = some b
  · exact hold k b j e hj he
  · rcases h.jmp k b j hb e hj with h1 | h1 | ⟨k', b', -, hb', hj'⟩
    · omega
    · exact hX (he ▸ h1)
    · exact hold k' b' j hb' hj' he

theorem mem_bondCons {e : Nat × Lazy S} {o : Nat} {l : Lazy S} {rest : List (Nat × Lazy S)} :
    e ∈ bondEntries ((o, l) :: rest) ↔ e = (o, l) ∨ e ∈ entries l ∨ e ∈ bondEntries rest := by
  simp [bondEntries, or_assoc]

theorem mem_forkCons {e : Nat × Lazy S} {oy on : Nat} {y n : Lazy S} {rest : List (ForkE S)} :
    e ∈ forkEntries (((oy, y), (on, n)) :: rest) ↔
      e = (oy, y) ∨ e ∈ entries y ∨ e = (on, n) ∨ e ∈ entries n ∨ e ∈ forkEntries rest := by
  simp [forkEntries, or_assoc]

/-- The entries of a forked tree: below `B0`, no soft head and no soft `last` (O51o's run fact). -/
def EOk (sf : Map SoftCall) (B0 : Nat) (es : List (Nat × Lazy S)) : Prop :=
  ∀ e ∈ es, e.1 < B0 ∧ ∀ o c, HoonMap.get sf o = some c → c.head ≠ e.1 ∧ c.last ≠ e.1

/-- Two ghost lists with the same nodes, in any order and grouping. -/
macro "twq" : tactic => `(tactic| (intro x q; simp only [tw_append, tw_cons, entries, bondEntries, forkEntries,
  List.cons_append, List.append_assoc, List.nil_append, ofSure, Lazy.sure_mk, or_assoc, or_comm, or_left_comm]))

section Loop
variable [MapKeys Map] {Γ : Type} [GMark Γ] {sf : Map SoftCall} {Base : List (GEl S Γ)} {γ : Γ} {rc B0 re0 : Nat}

/-- The statement of `fi_forkLoop` at a lazy entry `y`. -/
def LoopP (sf : Map SoftCall) (Base : List (GEl S Γ)) (γ : Γ) (rc B0 re0 : Nat) (y : Lazy S) : Prop :=
  ∀ (o o0 o1 : Nat) (R : List (Nat × Lazy S)) (g g' : Comp.Gen Map)
    (p : Lazy S × Lazy S), FI sf Base γ rc B0 re0 (entries y ++ R) g →
    (∀ q ∈ flattenNeed y.sure.ned, ∃ x, TW R x q) → EOk sf B0 (entries y) →
    (∀ x, x = o0 ∨ x = o1 ∨ x = o → HoonMap.get g.blocks x = Option.none ∧ B0 ≤ x ∧ x < g.bo) →
    o0 ≠ o1 → o ≠ o0 → o ≠ o1 →
    (∀ k b (j : Jmp), HoonMap.get g.blocks k = some b → j ∈ getJmps b.fin →
      j.there ≠ o0 ∧ j.there ≠ o1 ∧ j.there ≠ o) →
    (forkLoop rc y o o0 o1 : CM Map (Lazy S × Lazy S)) g = some (p, g') →
    FI sf Base γ rc B0 re0 ((o0, p.1) :: (o1, p.2) :: (entries p.1 ++ entries p.2 ++ R)) g' ∧
      FFr B0 g.bo (fun x => x = o0 ∨ x = o1 ∨ x = o) g g' ∧
      HoonMap.get g'.blocks o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed p.1.sure.ned).map some, g.bo⟩⟩ ∧
      HoonMap.get g'.blocks o1 = some ⟨[], [], Termin.hop ⟨(flattenNeed p.2.sure.ned).map some, g.bo⟩⟩ ∧
      HoonMap.get g'.blocks g.bo = some ⟨flattenNeed y.sure.ned, [], Termin.hop (jmp0 o)⟩ ∧
      HoonMap.get g'.blocks o = Option.none ∧
      Iso (fun x => x = o0 ∨ x = o1 ∨ x = g.bo ∨ x = o) g'.blocks ∧
      (∀ e ∈ entries p.1 ++ entries p.2, g.bo < e.1 ∧ e.1 < g'.bo)

/-- The statement of `fi_forkForks` at the forks `fk`. -/
def ForksP (sf : Map SoftCall) (Base : List (GEl S Γ)) (γ : Γ) (rc B0 re0 : Nat) (fk : List (ForkE S)) : Prop :=
  ∀ (R : List (Nat × Lazy S)) (g g' : Comp.Gen Map)
    (p : List (ForkE S) × List (ForkE S)), FI sf Base γ rc B0 re0 (forkEntries fk ++ R) g →
    EOk sf B0 (forkEntries fk) →
    (forkForks rc fk : CM Map (List (ForkE S) × List (ForkE S))) g = some (p, g') →
    FI sf Base γ rc B0 re0 (forkEntries p.1 ++ forkEntries p.2 ++ R) g' ∧ FFr B0 g.bo (fun _ => False) g g' ∧
      (∀ e ∈ forkEntries p.1 ++ forkEntries p.2, g.bo ≤ e.1 ∧ e.1 < g'.bo)

/-- The statement of `fi_forkBonds` at the bonds `bd`. -/
def BondsP (sf : Map SoftCall) (Base : List (GEl S Γ)) (γ : Γ) (rc B0 re0 : Nat) (bd : List (Nat × Lazy S)) : Prop :=
  ∀ (R : List (Nat × Lazy S)) (g g' : Comp.Gen Map)
    (p : List (Nat × Lazy S) × List (Nat × Lazy S)), FI sf Base γ rc B0 re0 (bondEntries bd ++ R) g →
    EOk sf B0 (bondEntries bd) →
    (forkBonds rc bd : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) g = some (p, g') →
    FI sf Base γ rc B0 re0 (bondEntries p.1 ++ bondEntries p.2 ++ R) g' ∧ FFr B0 g.bo (fun _ => False) g g' ∧
      (∀ e ∈ bondEntries p.1 ++ bondEntries p.2, g.bo ≤ e.1 ∧ e.1 < g'.bo)

variable (C : FC sf Base rc B0 re0)
include C

/-- **`+fork`'s loop at a lazy entry `y` at `FI`** (track O51q): from the ghost `entries y ++ R` (the entry's own
node in `R`, `hP`) and the reserved labels `o0`, `o1`, `o` (empty, from `B0` on, below `bo`, jumped to by no block),
to the ghost with the kids' trees `(o0, p.1)`, `(o1, p.2)` in place of `entries y`; the frame from `bo` on and at
the reserved labels; the zone `o0, o1, bo, o` in place and isolated; the kids' entries at fresh labels. -/
theorem fi_loopStep (sur : Sure S) (fk : List (ForkE S)) (bd : List (Nat × Lazy S))
    (IF : ForksP sf Base γ rc B0 re0 fk) (IB : BondsP sf Base γ rc B0 re0 bd) : LoopP sf Base γ rc B0 re0 (mk sur fk bd) := by
    intro o o0 o1 R g g' p F hP hOk hb h01 ho0 ho1 hnj e
    rw [forkLoop] at e
    obtain ⟨⟨s0, s1⟩, gs, e1, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨f0, f1⟩, g2, e2, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨b0, b1⟩, g3, e3, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨F1, hbo1, -, hbl1, hiso1, Fr1⟩ := fi_forkSure C F
      (fun q hq => let ⟨x, hx⟩ := hP q hq; ⟨x, tw_append.mpr (Or.inr hx)⟩) hb hnj e1
    dsimp only at F1 hbl1
    have hOkF : EOk sf B0 (forkEntries fk) := fun e he => hOk e (by simp [entries, he])
    have hOkB : EOk sf B0 (bondEntries bd) := fun e he => hOk e (by simp [entries, he])
    obtain ⟨F2, Fr2, E2⟩ := IF ((o0, ofSure s0) :: (o1, ofSure s1) :: (bondEntries bd ++ R)) gs g2 _
      (F1.congr (by twq)) hOkF e2
    obtain ⟨F3, Fr3, E3⟩ := IB
      (forkEntries f0 ++ forkEntries f1 ++ ((o0, ofSure s0) :: (o1, ofSure s1) :: R)) g2 g3 _
      (F2.congr (by twq)) hOkB e3
    dsimp only at F2 Fr2 E2 F3 Fr3 E3
    have b2 := Fr2.bo
    have b3 := Fr3.bo
    have hgo := (hb o (Or.inr (Or.inr rfl)))
    have hg0 := (hb o0 (Or.inl rfl))
    have hg1 := (hb o1 (Or.inr (Or.inl rfl)))
    have FrZ : FFr B0 gs.bo (fun _ => False) gs g3 := Fr2.trans (Fr3.mono b2 fun _ h => h.elim)
    have gZ : ∀ x, B0 ≤ x → x < gs.bo → HoonMap.get g3.blocks x = HoonMap.get gs.blocks x :=
      fun x h1 h2 => FrZ.get h1 h2 id
    refine ⟨F3.congr (by twq), Fr1.trans (FrZ.mono (by omega) fun _ h => h.elim), ?_, ?_, ?_, ?_,
      FrZ.iso (fun x hx => ⟨by rcases hx with rfl | rfl | rfl | rfl <;> omega, by
        rcases hx with rfl | rfl | rfl | rfl <;> omega, id⟩) hiso1, ?_⟩
    · rw [gZ o0 hg0.2.1 (by omega), hbl1]; simp only [fsBlocks, Lazy.sure_mk]
      rw [get_put_ne h01, get_put_self]
    · rw [gZ o1 hg1.2.1 (by omega), hbl1]; simp only [fsBlocks, Lazy.sure_mk]
      rw [get_put_self]
    · rw [gZ g.bo (by omega) (by omega), hbl1]; simp only [fsBlocks]
      rw [get_put_ne (by omega), get_put_ne (by omega), get_put_self]
    · rw [gZ o hgo.2.1 (by omega), hbl1]; simp only [fsBlocks]
      rw [get_put_ne ho1, get_put_ne ho0, get_put_ne (by omega)]; exact hgo.1
    · simp only [entries, List.forall_mem_append]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      all_goals intro e he
      · have := E3 e (List.mem_append_left _ he); omega
      · have := E2 e (List.mem_append_left _ he); omega
      · have := E3 e (List.mem_append_right _ he); omega
      · have := E2 e (List.mem_append_right _ he); omega


theorem fi_forksNil : ForksP sf Base γ rc B0 re0 [] := by
    intro R g g' p F hOk e
    rw [forkForks] at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨F.congr (by twq), FFr.same rfl (Nat.le_refl _) (Nat.le_refl _), fun e he => by simp [forkEntries] at he⟩

set_option maxHeartbeats 1000000 in
/-- **`+fork`'s loop over forks at `FI`** (track O51q): from the ghost `forkEntries fk ++ R` to the kids' trees in
place of `forkEntries fk`, the frame from `bo` on, the kids' entries at fresh labels. -/
theorem fi_forksCons (oy on : Nat) (y n : Lazy S) (rest : List (ForkE S)) (IY : LoopP sf Base γ rc B0 re0 y)
    (IN : LoopP sf Base γ rc B0 re0 n) (IR : ForksP sf Base γ rc B0 re0 rest) : ForksP sf Base γ rc B0 re0 (((oy, y), (on, n)) :: rest) := by
    intro R g g' p F hOk e
    rw [forkForks] at e
    -- six `+oo`, two `+copy-tag`
    obtain ⟨a1, g1, e1, e⟩ := bind_some e
    obtain ⟨rfl, bo1, bl1, c1, q1, d1⟩ := oo_full e1
    obtain ⟨a2, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, bo2, bl2, c2, q2, d2⟩ := oo_full e2
    obtain ⟨a3, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, bo3, bl3, c3, q3, d3⟩ := oo_full e3
    obtain ⟨a4, g4, e4, e⟩ := bind_some e
    obtain ⟨rfl, bo4, bl4, c4, q4, d4⟩ := oo_full e4
    obtain ⟨a5, g5, e5, e⟩ := bind_some e
    obtain ⟨rfl, bo5, bl5, c5, q5, d5⟩ := oo_full e5
    obtain ⟨a6, g6, e6, e⟩ := bind_some e
    obtain ⟨rfl, bo6, bl6, c6, q6, d6⟩ := oo_full e6
    obtain ⟨u7, g7, e7, e⟩ := bind_some e
    obtain ⟨bo7, bl7, c7, q7, d7⟩ := copyTag_full e7
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    obtain ⟨bo8, bl8, c8, q8, d8⟩ := copyTag_full e8
    obtain ⟨⟨ly0, ly1⟩, g9, e9, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨ln0, ln1⟩, g10, e10, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨py, g11, e11, e⟩ := bind_some e
    obtain ⟨pn, g12, e12, e⟩ := bind_some e
    obtain ⟨i1y, g13, e13, e⟩ := bind_some e
    obtain ⟨i1n, g14, e14, e⟩ := bind_some e
    obtain ⟨u15, g15, e15, e⟩ := bind_some e
    obtain ⟨u16, g16, e16, e⟩ := bind_some e
    obtain ⟨⟨t0, t1⟩, g17, e17, e⟩ := bind_some e
    dsimp only at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hOkY := hOk (oy, y) (by simp [forkEntries])
    have hOkN := hOk (on, n) (by simp [forkEntries])
    have hB0 := F.B0bo
    have B8 : g8.blocks = g.blocks := by rw [bl8, bl7, bl6, bl5, bl4, bl3, bl2, bl1]
    have F8 := fi_same F B8 (by rw [c8, c7, c6, c5, c4, c3, c2, c1]) (by rw [q8, q7, q6, q5, q4, q3, q2, q1])
      (by rw [d8, d7, d6, d5, d4, d3, d2, d1]) (by omega)
    have j8 : ∀ k b (j : Jmp), HoonMap.get g8.blocks k = some b → j ∈ getJmps b.fin → j.there < g.bo :=
      fun k b j hb hj => by rw [B8] at hb; exact F.St.jmp k b j hb hj
    -- the yes kid's loop (kids `g.bo`, `g1.bo`, reserved `g4.bo`)
    obtain ⟨F9, Fr9, hk0y, hk1y, hbjy, ho2y, iso9, E9⟩ := IY g4.bo g.bo g1.bo
      ((oy, y) :: (on, n) :: (entries n ++ forkEntries rest ++ R)) g8 g9 (ly0, ly1) (F8.congr (by twq))
      (fun q hq => ⟨oy, tw_cons.mpr (Or.inl ⟨rfl, hq⟩)⟩) (fun e he => hOk e (by simp [forkEntries, he]))
      (fun x hx => by
        have : g.bo ≤ x ∧ x < g.bo + 6 := by rcases hx with rfl | rfl | rfl <;> omega
        exact ⟨by rw [B8]; exact labLt_none F.St.lab this.1, by omega, by omega⟩)
      (by omega) (by omega) (by omega)
      (fun k b j hb hj => by have := j8 k b j hb hj; exact ⟨by omega, by omega, by omega⟩) e9
    dsimp only at F9 hk0y hk1y E9
    have lt9 : g8.bo < g9.bo := F9.St.lab _ _ hbjy
    -- the no kid's loop (kids `g2.bo`, `g3.bo`, reserved `g5.bo`)
    have n9 : ∀ x, x = g2.bo ∨ x = g3.bo ∨ x = g5.bo → HoonMap.get g9.blocks x = HoonMap.get g8.blocks x :=
      fun x hx => by rcases hx with rfl | rfl | rfl <;> exact Fr9.get (by omega) (by omega) (by omega)
    have nj9 : ∀ r, r = g2.bo ∨ r = g3.bo ∨ r = g5.bo → ∀ k b (j : Jmp), HoonMap.get g9.blocks k = some b →
        j ∈ getJmps b.fin → j.there ≠ r := fun r hr => by
      rcases hr with rfl | rfl | rfl <;>
        exact Fr9.nj (fun k b j hb hj => by have := j8 k b j hb hj; omega) (by omega) (by omega)
    obtain ⟨F10, Fr10, hk0n, hk1n, hbjn, ho2n, iso10, E10⟩ := IN g5.bo g2.bo g3.bo
      ((on, n) :: (g.bo, ly0) :: (g1.bo, ly1) :: (entries ly0 ++ entries ly1 ++ ((oy, y) :: (forkEntries rest ++ R))))
      g9 g10 (ln0, ln1) (F9.congr (by twq))
      (fun q hq => ⟨on, tw_cons.mpr (Or.inl ⟨rfl, hq⟩)⟩) (fun e he => hOk e (by simp [forkEntries, he]))
      (fun x hx => by
        have : g.bo ≤ x ∧ x < g.bo + 6 := by rcases hx with rfl | rfl | rfl <;> omega
        refine ⟨?_, by omega, by omega⟩
        rw [n9 x (by rcases hx with rfl | rfl | rfl <;> omega), B8]; exact labLt_none F.St.lab this.1)
      (by omega) (by omega) (by omega)
      (fun k b j hb hj => ⟨nj9 _ (Or.inl rfl) k b j hb hj, nj9 _ (Or.inr (Or.inl rfl)) k b j hb hj,
        nj9 _ (Or.inr (Or.inr rfl)) k b j hb hj⟩) e10
    dsimp only at F10 hk0n hk1n E10
    have lt10 : g9.bo < g10.bo := F10.St.lab _ _ hbjn
    have z10 : ∀ x, x = g.bo ∨ x = g1.bo ∨ x = g8.bo ∨ x = g4.bo →
        HoonMap.get g10.blocks x = HoonMap.get g9.blocks x :=
      fun x hx => by rcases hx with rfl | rfl | rfl | rfl <;> exact Fr10.get (by omega) (by omega) (by omega)
    have isoY10 := Fr10.iso (Z := fun x => x = g.bo ∨ x = g1.bo ∨ x = g8.bo ∨ x = g4.bo)
      (fun x hx => by rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩) iso9
    -- two `+proxy`
    obtain ⟨F11, rfl, re11, bl11, bo11, hpy11, cd11⟩ := fi_proxy C F10 e11
    obtain ⟨F12, rfl, re12, bl12, bo12, hpy12, cd12⟩ := fi_proxy C F11 e12
    have hpyY : ∃ tag, HoonMap.get g12.cond g10.re = some (rc, tag) := by rw [cd12 _ (by omega)]; exact hpy11
    have B12 : g12.blocks = g10.blocks := by rw [bl12, bl11]
    -- two `%brz`
    obtain ⟨F13, rfl, bo13, re13, cd13, bl13, isoIy, Fr13⟩ := fi_brz C F12 (by rw [B12]; exact isoY10)
      (fun x hx => by rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩) (by omega) e13
    have isoN13 := Fr13.iso (Z := fun x => x = g2.bo ∨ x = g3.bo ∨ x = g9.bo ∨ x = g5.bo)
      (fun x hx => by rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩)
      (by rw [B12]; exact iso10)
    obtain ⟨F14, rfl, bo14, re14, cd14, bl14, isoIn, Fr14⟩ := fi_brz C F13 isoN13
      (fun x hx => by rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩) (by omega) e14
    have isoIy14 := Fr14.iso (Z := PC g12.bo g.bo g1.bo g8.bo g4.bo)
      (fun x hx => by rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> exact ⟨by omega, by omega, by omega⟩) isoIy
    have G14 : ∀ x, x < g12.bo → HoonMap.get g14.blocks x = HoonMap.get g10.blocks x := fun x hx => by
      rw [bl14, get_put_ne (by omega), bl13, get_put_ne (by omega), B12]
    -- `+insert-hop` at the yes entry
    have q0 : ∀ x q, TW (forkEntries (((oy, y), (on, n)) :: rest) ++ R) x q ↔
        TW ((oy, y) :: (on, n) :: (entries y ++ entries n) ++ (forkEntries rest ++ R)) x q := by twq
    have Pb : TWL (· < g.bo) (forkEntries rest ++ R) :=
      F.twl.sub fun x q h => (q0 x q).mpr (tw_append.mpr (Or.inr h))
    have q15 : ∀ x q, TW ((g2.bo, ln0) :: (g3.bo, ln1) :: (entries ln0 ++ entries ln1 ++ ((on, n) :: (g.bo, ly0) ::
          (g1.bo, ly1) :: (entries ly0 ++ entries ly1 ++ ((oy, y) :: (forkEntries rest ++ R)))))) x q ↔
        TW ((oy, y) :: (g2.bo, ln0) :: (g3.bo, ln1) :: (entries ln0 ++ entries ln1 ++ ((on, n) :: (g.bo, ly0) ::
          (g1.bo, ly1) :: (entries ly0 ++ entries ly1 ++ (forkEntries rest ++ R))))) x q := by twq
    have P15 : TWL (fun x => x < g.bo ∨ x = g2.bo ∨ x = g3.bo ∨ x = g.bo ∨ x = g1.bo ∨ (g9.bo < x ∧ x < g10.bo) ∨
        (g8.bo < x ∧ x < g9.bo)) ((g2.bo, ln0) :: (g3.bo, ln1) :: (entries ln0 ++ entries ln1 ++ ((on, n) ::
          (g.bo, ly0) :: (g1.bo, ly1) :: (entries ly0 ++ entries ly1 ++ (forkEntries rest ++ R))))) :=
      TWL.cons (Or.inr (Or.inl rfl)) (TWL.cons (Or.inr (Or.inr (Or.inl rfl)))
        (TWL.append (TWL.ofMem fun e he => by have := E10 e he; omega)
          (TWL.cons (Or.inl (Nat.lt_of_lt_of_le hOkN.1 hB0)) (TWL.cons (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            (TWL.cons (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
              (TWL.append (TWL.ofMem fun e he => by have := E9 e he; omega) (Pb.mono fun x h => Or.inl h)))))))
    obtain ⟨F15, bo15, re15, cd15, Fr15⟩ := fi_island C (F14.congr q15) hOkY.1 hOkY.2
      (by rw [bl14, get_put_ne (by omega), bl13]; exact get_put_self)
      (by rw [G14 _ (by omega), z10 _ (Or.inl rfl)]; exact hk0y)
      (by rw [G14 _ (by omega), z10 _ (Or.inr (Or.inl rfl))]; exact hk1y)
      (by rw [G14 _ (by omega), z10 _ (Or.inr (Or.inr (Or.inl rfl)))]; exact hbjy)
      (by rw [G14 _ (by omega), z10 _ (Or.inr (Or.inr (Or.inr rfl)))]; exact ho2y) (by omega) isoIy14
      (fun x hx => by rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> omega)
      (fun q hq => by simp only [tw_cons, tw_append]; simp [hq])
      (fun q hq => by simp only [tw_cons, tw_append]; simp [hq])
      (fun q => ⟨fun h => by have := P15 _ q h; omega, fun h => by have := P15 _ q h; omega,
        fun h => by have := P15 _ q h; omega⟩)
      (by rw [cd14, cd13]; exact hpyY) e15
    -- `+insert-hop` at the no entry
    have q16 : ∀ x q, TW ((g2.bo, ln0) :: (g3.bo, ln1) :: (entries ln0 ++ entries ln1 ++ ((on, n) :: (g.bo, ly0) ::
          (g1.bo, ly1) :: (entries ly0 ++ entries ly1 ++ (forkEntries rest ++ R))))) x q ↔
        TW ((on, n) :: (g2.bo, ln0) :: (g3.bo, ln1) :: (entries ln0 ++ entries ln1 ++ ((g.bo, ly0) ::
          (g1.bo, ly1) :: (entries ly0 ++ entries ly1 ++ (forkEntries rest ++ R))))) x q := by twq
    have P16 := P15.sub fun x q h => (q16 x q).mpr (tw_cons.mpr (Or.inr h))
    have G15 : ∀ x, B0 ≤ x → x < g14.bo → x ≠ g4.bo → x ≠ g12.bo →
        HoonMap.get g15.blocks x = HoonMap.get g14.blocks x := fun x h1 h2 h3 h4 => Fr15.get h1 h2 (by omega)
    have isoIn15 := Fr15.iso (Z := PC g13.bo g2.bo g3.bo g9.bo g5.bo)
      (fun x hx => by rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> exact ⟨by omega, by omega, by omega⟩) isoIn
    obtain ⟨F16, bo16, re16, cd16, Fr16⟩ := fi_island C (F15.congr q16) hOkN.1 hOkN.2
      (by rw [G15 _ (by omega) (by omega) (by omega) (by omega), bl14]; exact get_put_self)
      (by rw [G15 _ (by omega) (by omega) (by omega) (by omega), G14 _ (by omega)]; exact hk0n)
      (by rw [G15 _ (by omega) (by omega) (by omega) (by omega), G14 _ (by omega)]; exact hk1n)
      (by rw [G15 _ (by omega) (by omega) (by omega) (by omega), G14 _ (by omega)]; exact hbjn)
      (by rw [G15 _ (by omega) (by omega) (by omega) (by omega), G14 _ (by omega)]; exact ho2n) (by omega) isoIn15
      (fun x hx => by rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> omega)
      (fun q hq => tw_cons.mpr (Or.inl ⟨rfl, hq⟩))
      (fun q hq => tw_cons.mpr (Or.inr (tw_cons.mpr (Or.inl ⟨rfl, hq⟩))))
      (fun q => ⟨fun h => by have := P16 _ q h; omega, fun h => by have := P16 _ q h; omega,
        fun h => by have := P16 _ q h; omega⟩)
      (by rw [cd15, cd14, cd13]; exact hpy12) e16
    -- the rest
    obtain ⟨F17, Fr17, E17⟩ := IR
      ((g2.bo, ln0) :: (g3.bo, ln1) :: (entries ln0 ++ entries ln1 ++ ((g.bo, ly0) :: (g1.bo, ly1) ::
        (entries ly0 ++ entries ly1 ++ R)))) g16 g17 _ (F16.congr (by twq))
      (fun e he => hOk e (by simp [forkEntries, he])) e17
    dsimp only at F17 Fr17 E17
    have b9 := Fr9.bo
    have b10 := Fr10.bo
    have b15 := Fr15.bo
    have b16 := Fr16.bo
    have b17 := Fr17.bo
    refine ⟨F17.congr (by twq), ?_, ?_⟩
    · have T8 : FFr B0 g.bo (fun _ => False) g g8 := FFr.same B8 (by omega)
        (by rw [q8, q7, q6, q5, q4, q3, q2, q1]; exact Nat.le_refl _)
      have T9 := Fr9.mono (L' := g.bo) (X' := fun _ => False) (by omega)
        (fun x hx => Or.inl (by rcases hx with rfl | rfl | rfl <;> omega))
      have T10 := Fr10.mono (L' := g.bo) (X' := fun _ => False) (by omega)
        (fun x hx => Or.inl (by rcases hx with rfl | rfl | rfl <;> omega))
      have T12 : FFr B0 g.bo (fun _ => False) g10 g12 := FFr.same B12 (by omega) (by omega)
      have T13 := Fr13.mono (L' := g.bo) (X' := fun _ => False) (by omega)
        (fun x hx => Or.inl (by rcases hx with rfl | rfl <;> omega))
      have T14 := Fr14.mono (L' := g.bo) (X' := fun _ => False) (by omega)
        (fun x hx => Or.inl (by rcases hx with rfl | rfl <;> omega))
      have T15 := Fr15.mono (L' := g.bo) (X' := fun _ => False) (by omega)
        (fun x hx => Or.inl (by rcases hx with rfl | rfl <;> omega))
      have T16 := Fr16.mono (L' := g.bo) (X' := fun _ => False) (by omega)
        (fun x hx => Or.inl (by rcases hx with rfl | rfl <;> omega))
      have T17 := Fr17.mono (L' := g.bo) (X' := fun _ => False) (by omega) (fun _ h => h.elim)
      exact T8.trans (T9.trans (T10.trans (T12.trans (T13.trans (T14.trans (T15.trans (T16.trans T17)))))))
    · intro e he
      rcases List.mem_append.mp he with he | he <;> rcases mem_forkCons.mp he with rfl | he | rfl | he | he
      all_goals first
        | (dsimp only; exact ⟨by omega, by omega⟩)
        | (have := E9 e (List.mem_append_left _ he); exact ⟨by omega, by omega⟩)
        | (have := E9 e (List.mem_append_right _ he); exact ⟨by omega, by omega⟩)
        | (have := E10 e (List.mem_append_left _ he); exact ⟨by omega, by omega⟩)
        | (have := E10 e (List.mem_append_right _ he); exact ⟨by omega, by omega⟩)
        | (have := E17 e (List.mem_append_left _ he); exact ⟨by omega, by omega⟩)
        | (have := E17 e (List.mem_append_right _ he); exact ⟨by omega, by omega⟩)


theorem fi_bondsNil : BondsP sf Base γ rc B0 re0 [] := by
    intro R g g' p F hOk e
    rw [forkBonds] at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨F.congr (by twq), FFr.same rfl (Nat.le_refl _) (Nat.le_refl _), fun e he => by simp [bondEntries] at he⟩

/-- **`+fork`'s loop over bonds at `FI`** (track O51q), as `fi_forkForks`. -/
theorem fi_bondsCons (ob : Nat) (lb : Lazy S) (rest : List (Nat × Lazy S)) (IL : LoopP sf Base γ rc B0 re0 lb)
    (IR : BondsP sf Base γ rc B0 re0 rest) : BondsP sf Base γ rc B0 re0 ((ob, lb) :: rest) := by
    intro R g g' p F hOk e
    rw [forkBonds] at e
    obtain ⟨a1, g1, e1, e⟩ := bind_some e
    obtain ⟨rfl, bo1, bl1, c1, q1, d1⟩ := oo_full e1
    obtain ⟨a2, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, bo2, bl2, c2, q2, d2⟩ := oo_full e2
    obtain ⟨a3, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, bo3, bl3, c3, q3, d3⟩ := oo_full e3
    obtain ⟨u4, g4, e4, e⟩ := bind_some e
    obtain ⟨bo4, bl4, c4, q4, d4⟩ := copyTag_full e4
    obtain ⟨⟨l0, l1⟩, g5, e5, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨py, g6, e6, e⟩ := bind_some e
    obtain ⟨i1, g7, e7, e⟩ := bind_some e
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    obtain ⟨⟨t0, t1⟩, g9, e9, e⟩ := bind_some e
    dsimp only at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hOk0 := hOk (ob, lb) (by simp [bondEntries])
    have hB0 := F.B0bo
    have B4 : g4.blocks = g.blocks := by rw [bl4, bl3, bl2, bl1]
    have F4 : FI sf Base γ rc B0 re0 (entries lb ++ ((ob, lb) :: (bondEntries rest ++ R))) g4 :=
      (fi_same F B4 (by rw [c4, c3, c2, c1]) (by rw [q4, q3, q2, q1]) (by rw [d4, d3, d2, d1]) (by omega)).congr
        (by twq)
    -- the nested loop at `lb`, at the kids `g.bo`, `g.bo + 1` and the reserved `o2 = g.bo + 2`
    obtain ⟨F5, Fr5, hk0, hk1, hbj, ho2, iso5, E5⟩ := IL g2.bo g.bo g1.bo _ g4 g5 (l0, l1) F4
      (fun q hq => ⟨ob, tw_cons.mpr (Or.inl ⟨rfl, hq⟩)⟩) (fun e he => hOk e (by simp [bondEntries, he]))
      (fun x hx => by
        have : g.bo ≤ x ∧ x < g.bo + 3 := by rcases hx with rfl | rfl | rfl <;> omega
        exact ⟨by rw [B4]; exact labLt_none F.St.lab this.1, by omega, by omega⟩)
      (by omega) (by omega) (by omega)
      (fun k b j hb hj => by rw [B4] at hb; have : j.there < g.bo := F.St.jmp k b j hb hj; exact ⟨by omega, by omega, by omega⟩) e5
    dsimp only at F5 hk0 hk1 E5
    have lt5 : g4.bo < g5.bo := F5.St.lab _ _ hbj
    -- `+proxy`, the `%brz`
    obtain ⟨F6, rfl, re6, bl6, bo6, hpy6, cd6⟩ := fi_proxy C F5 e6
    obtain ⟨F7, rfl, bo7, re7, cd7, bl7, iso7, Fr7⟩ := fi_brz C F6 (by rw [bl6]; exact iso5)
      (fun x hx => by rcases hx with rfl | rfl | rfl | rfl <;> omega) (by omega) e7
    have g7at : ∀ x, x < g6.bo → HoonMap.get g7.blocks x = HoonMap.get g5.blocks x := fun x hx => by
      rw [bl7, get_put_ne (by omega), bl6]
    -- `+insert-hop`
    have q7 : ∀ x q, TW ((g.bo, l0) :: (g1.bo, l1) :: (entries l0 ++ entries l1 ++ ((ob, lb) :: (bondEntries rest ++ R))))
        x q ↔ TW ((ob, lb) :: ((g.bo, l0) :: (g1.bo, l1) :: (entries l0 ++ entries l1 ++ (bondEntries rest ++ R)))) x q :=
      by twq
    have q0 : ∀ x q, TW (bondEntries ((ob, lb) :: rest) ++ R) x q ↔ TW ((ob, lb) :: entries lb ++ (bondEntries rest ++ R)) x q :=
      by twq
    have P8 : TWL (fun x => x < g.bo ∨ x = g.bo ∨ x = g1.bo ∨ (g4.bo < x ∧ x < g5.bo))
        ((g.bo, l0) :: (g1.bo, l1) :: (entries l0 ++ entries l1 ++ (bondEntries rest ++ R))) :=
      TWL.cons (Or.inr (Or.inl rfl)) (TWL.cons (Or.inr (Or.inr (Or.inl rfl)))
        (TWL.append (TWL.ofMem fun e he => Or.inr (Or.inr (Or.inr (E5 e he))))
          ((F.twl.sub fun x q h => (q0 x q).mpr (tw_append.mpr (Or.inr h))).mono fun x h => Or.inl h)))
    obtain ⟨F8, bo8, re8, cd8, Fr8⟩ := fi_island C (F7.congr q7) hOk0.1 hOk0.2
      (by rw [bl7]; exact get_put_self) (by rw [g7at _ (by omega)]; exact hk0) (by rw [g7at _ (by omega)]; exact hk1)
      (by rw [g7at _ (by omega)]; exact hbj) (by rw [g7at _ (by omega)]; exact ho2) (by omega) iso7
      (fun x hx => by rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> omega)
      (fun q hq => tw_cons.mpr (Or.inl ⟨rfl, hq⟩)) (fun q hq => tw_cons.mpr (Or.inr (tw_cons.mpr (Or.inl ⟨rfl, hq⟩))))
      (fun q => ⟨fun h => by have := P8 _ q h; omega, fun h => by have := P8 _ q h; omega,
        fun h => by have := P8 _ q h; omega⟩)
      (by rw [cd7]; exact hpy6) e8
    -- the rest
    obtain ⟨F9, Fr9, E9⟩ := IR ((g.bo, l0) :: (g1.bo, l1) :: (entries l0 ++ entries l1 ++ R)) g8 g9 _
      (F8.congr (by twq)) (fun e he => hOk e (by simp [bondEntries, he])) e9
    dsimp only at F9 Fr9 E9
    have b5 := Fr5.bo
    have b8 := Fr8.bo
    have b9 := Fr9.bo
    refine ⟨F9.congr (by twq), ?_, ?_⟩
    · have T4 : FFr B0 g.bo (fun _ => False) g g4 := FFr.same B4 (by omega) (by rw [q4, q3, q2, q1]; exact Nat.le_refl _)
      have T5 := Fr5.mono (L' := g.bo) (X' := fun _ => False) (by omega)
        (fun x hx => Or.inl (by rcases hx with rfl | rfl | rfl <;> omega))
      have T6 : FFr B0 g.bo (fun _ => False) g5 g6 := FFr.same bl6 (by omega) (by omega)
      have T7 := Fr7.mono (L' := g.bo) (X' := fun _ => False) (by omega)
        (fun x hx => Or.inl (by rcases hx with rfl | rfl <;> omega))
      have T8 := Fr8.mono (L' := g.bo) (X' := fun _ => False) (by omega)
        (fun x hx => Or.inl (by rcases hx with rfl | rfl <;> omega))
      have T9 := Fr9.mono (L' := g.bo) (X' := fun _ => False) (by omega) (fun _ h => h.elim)
      exact T4.trans (T5.trans (T6.trans (T7.trans (T8.trans T9))))
    · intro e he
      rcases List.mem_append.mp he with he | he <;> rcases mem_bondCons.mp he with rfl | he | he
      all_goals first
        | (dsimp only; exact ⟨by omega, by omega⟩)
        | (have := E5 e (List.mem_append_left _ he); exact ⟨by omega, by omega⟩)
        | (have := E5 e (List.mem_append_right _ he); exact ⟨by omega, by omega⟩)
        | (have := E9 e (List.mem_append_left _ he); exact ⟨by omega, by omega⟩)
        | (have := E9 e (List.mem_append_right _ he); exact ⟨by omega, by omega⟩)

mutual
/-- **`+fork`'s loop at `FI`** (track O51q): the induction over `forkLoop` / `forkForks` / `forkBonds`, each step
`fi_loopStep`, `fi_forksCons`, `fi_bondsCons`. -/
theorem fi_forkLoop : ∀ y : Lazy S, LoopP sf Base γ rc B0 re0 y
  | mk sur fk bd => fi_loopStep C sur fk bd (fi_forkForks fk) (fi_forkBonds bd)
theorem fi_forkForks : ∀ fk : List (ForkE S), ForksP sf Base γ rc B0 re0 fk
  | [] => fi_forksNil C
  | ((oy, y), (on, n)) :: rest => fi_forksCons C oy on y n rest (fi_forkLoop y) (fi_forkLoop n) (fi_forkForks rest)
theorem fi_forkBonds : ∀ bd : List (Nat × Lazy S), BondsP sf Base γ rc B0 re0 bd
  | [] => fi_bondsNil C
  | (ob, lb) :: rest => fi_bondsCons C ob lb rest (fi_forkLoop lb) (fi_forkBonds rest)
end

end Loop

/-! ## The root: `dfGS_fork`, the field `hfork` -/

theorem sure_ofSure (s : Sure S) : (ofSure s).sure = s := rfl

/-- The trees of a `%next` element with no rider: its root at the target and its entries. -/
theorem mem_elsV_next0 {Γ : Type} {l : Lazy S} {t : Jmp} {γ : Γ} {Gs : List (GEl S Γ)} {z r : Nat} :
    r ∈ elsV ((CGoalL.next l t, ([] : List (Lazy S)), γ) :: Gs) z ↔
      (t.there = z ∧ r ∈ flattenNeed l.sure.ned) ∨ TW (entries l) z r ∨ r ∈ elsV Gs z := by
  rw [mem_elsV_cons, elEs_next]
  simp only [treeEs, List.flatMap_nil, List.append_nil, tw_cons, or_assoc]

/-- The registers of a `%next` element with no rider: its root at the target and its entries. -/
theorem tw_elEs_next0 {Γ : Type} {l : Lazy S} {t : Jmp} {γ : Γ} {z r : Nat} :
    TW (elEs ((CGoalL.next l t, ([] : List (Lazy S)), γ) : GEl S Γ)) z r ↔
      (t.there = z ∧ r ∈ flattenNeed l.sure.ned) ∨ TW (entries l) z r := by
  rw [elEs_next]
  simp only [treeEs, List.flatMap_nil, List.append_nil, tw_cons]

/-- **`hfork` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51q): `+fork` on the register `rc`.  The
root's `+fork-sure` (`dfGS_forkSure` at `laz.fork`, `laz.bond`), then the stack as the ghost form (`GS`: the base
of the root's kids `ofSure` and the pending `th`, the ghost holding `laz`'s entries), the loop over the forks and
the bonds (`fi_forkForks`, `fi_forkBonds`), and the ghost of the kids' entries read back as the kids' trees.
Track DF2: `hent` is gone; the pending element gets the marked ghost `γp` (`hγp`; the calculus' `pmG Pm γ`).  The
ghost form is apart where the kids' stack is (the ghost has no target, the kids lose registers); read back, the kids
gain the registers of their entries at the labels `o0`, `o1`, which no block jumps to (`FFr.nj`), so no target of
the rest reaches them (`DFApart.topFresh`).
Premises beyond the field's: `hrc` (`rc` a fresh orphan: below `re`, undefined modulo `unproxy`, of no tree and no req need; KIND:
run fact, EXECUTED by O51n, `m3.lean` `FK` lines, 158/158, raw-undefined with no key of `rc`, which gives it modulo
`unproxy`), `hok` (no entry of `laz` is a soft head or a soft `last`; KIND: run fact, EXECUTED by O51n, 158/158). -/
theorem dfGS_fork [MapKeys Map] {Γ : Type} [GMark Γ] (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ γp : Γ)
    (hγp : GMark.mark γp = true) (hhp : ∀ z ∈ GMark.held γp, z ∈ GMark.held γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (forkL nex rc) s = some (x, s'))
    (D : DFG ((nex.goal, R, γ) :: Gs) s) (St : DFSide ((nex.goal, R, γ) :: Gs) s)
    (hrc : rc < s.g.re ∧ ¬ Defd (unpM s.g) rc ∧ ∀ z, rc ∉ elsV ((nex.goal, R, γ) :: Gs) z ∧ rc ∉ softV s.soft z)
    (hok : ∀ e ∈ entries nex.laz, ∀ o c, HoonMap.get s.soft o = some c → c.head ≠ e.1 ∧ c.last ≠ e.1) :
    DFG ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γp) :: Gs) s' ∧
      DFSide ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γp) :: Gs) s' := by
  obtain ⟨⟨sur, fk, bd⟩, th⟩ := nex
  obtain ⟨g, sf⟩ := s
  obtain ⟨e', hsf⟩ := liftS_run e
  obtain ⟨g', sf'⟩ := s'
  dsimp only [NextL.goal] at e' hsf hL D St hrc hok ⊢
  have hsf2 : sf = sf' := hsf.symm
  subst hsf2
  unfold forkL at e'
  obtain ⟨o0, g1, e1, e'⟩ := bind_some e'
  obtain ⟨o1, g2, e2, e'⟩ := bind_some e'
  split at e'
  · cases e'
  obtain ⟨⟨l0, l1⟩, g3, e3, e'⟩ := bind_some e'
  dsimp only at e'
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  rw [forkLoop] at e3
  obtain ⟨⟨s0, s1⟩, gs, es1, e3⟩ := bind_some e3
  dsimp only at e3
  obtain ⟨⟨f0, f1⟩, g4, e4, e3⟩ := bind_some e3
  dsimp only at e3
  obtain ⟨⟨b0, b1⟩, g5, e5, e3⟩ := bind_some e3
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e3
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e3
  obtain ⟨rfl, bo1, bl1, c1, q1, d1⟩ := oo_full e1
  obtain ⟨rfl, bo2, bl2, c2, q2, d2⟩ := oo_full e2
  -- the root's `+fork-sure`
  have hO : forkSureO (fun m => liftS m) sur th.there (⟨g, sf⟩ : GenSf Map) =
      some (((g.bo, g1.bo), (s0, s1)), ⟨gs, sf⟩) := by
    show (liftS oo >>= fun o0 => liftS oo >>= fun o1 => liftS (forkSure sur th.there o0 o1) >>= fun p =>
      pure ((o0, o1), p)) (⟨g, sf⟩ : GenSf Map) = _
    simp only [bind, StateT.bind, liftS_mk sf e1, Option.bind_some]
    simp only [liftS_mk sf e2, Option.bind_some]
    simp only [liftS_mk sf es1, Option.bind_some]
    rfl
  obtain ⟨D3, St3⟩ := dfGS_forkSure (mk sur fk bd) th R γ γp hγp hhp Gs fk bd (fun x q => Iff.rfl) ⟨g, sf⟩ _ ⟨gs, sf⟩ hO D St
  dsimp only at D3 St3
  obtain ⟨hfr, hre, hbo, hcd, -, hbl⟩ := forkSure_gen (by rw [d2, d1]; exact St.drop) es1
  -- the ghost form
  let Base : List (GEl S Γ) := (CGoalL.next (ofSure s0) (jmp0 g.bo), [], γ) ::
    (CGoalL.next (ofSure s1) (jmp0 g1.bo), [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs
  have SE : StackEq ((CGoalL.next (mk s0 fk bd) (jmp0 g.bo), [], γ) ::
      (CGoalL.next (mk s1 fk bd) (jmp0 g1.bo), [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs)
      (GS Base γ (entries (mk sur fk bd))) := {
    tw := fun z r => by
      rw [mem_elsV_GS, mem_elsV_next0, mem_elsV_next0, mem_elsV_next0, mem_elsV_next0]
      simp only [entries_ofSure, tw_nil, entries, tw_append, sure_ofSure, Lazy.sure_mk, false_or, or_false, or_assoc, or_comm, or_left_comm,
        or_self, or_self_left]
    tg := fun t => by
      rw [tgts_GS]
      simp only [Base, List.mem_cons, or_and_right, exists_or, exists_eq_left, gTgts] }
  -- the orig stack's trees
  have hsub : ∀ z q, q ∈ elsV (GS Base γ (entries (mk sur fk bd))) z →
      q ∈ elsV ((CGoalL.next (mk sur fk bd) th, R, γ) :: Gs) z ∨ g.re ≤ q := fun z q h => by
    have hfr' : ∀ q, q ∈ flattenNeed s0.ned ∨ q ∈ flattenNeed s1.ned → g.re ≤ q := fun q hq => by
      have := (hfr q hq).1; rw [q2, q1] at this; exact this
    rcases mem_elsV_GS.mp h with h | h
    · exact Or.inl (mem_elsV_cons.mpr (Or.inl (by rw [elEs_next]; exact tw_append.mpr (Or.inl (tw_cons.mpr (Or.inr h))))))
    rcases mem_elsV_next0.mp h with ⟨-, h⟩ | h | h
    · exact Or.inr (hfr' q (Or.inl h))
    · rw [entries_ofSure] at h; exact absurd h tw_nil
    rcases mem_elsV_next0.mp h with ⟨-, h⟩ | h | h
    · exact Or.inr (hfr' q (Or.inr h))
    · rw [entries_ofSure] at h; exact absurd h tw_nil
    rcases mem_elsV_cons.mp h with h | h
    · rw [elEs_next] at h
      rcases tw_append.mp h with h | h
      · rcases tw_cons.mp h with ⟨-, h⟩ | h
        · exact absurd h (by simp [ofSure, Sure.bunt, flattenNeed])
        · rw [entries_ofSure] at h; exact absurd h tw_nil
      · exact Or.inl (mem_elsV_cons.mpr (Or.inl (by rw [elEs_next]; exact tw_append.mpr (Or.inr h))))
    · exact Or.inl (mem_elsV_cons.mpr (Or.inr h))
  have hrcV : ∀ z, rc ∉ elsV (GS Base γ (entries (mk sur fk bd))) z := fun z h => by
    rcases hsub z rc h with h | h
    · exact (hrc.2.2 z).1 h
    · have := hrc.1; omega
  have hreg : g.re ≤ gs.re := by rw [← q1, ← q2]; exact hre
  have hgsb : gs.bo = g.bo + 3 := by rw [hbo, bo2, bo1]
  have C : FC sf Base rc gs.bo gs.re := {
    rcre := Nat.lt_of_lt_of_le hrc.1 hreg
    bv := fun x q h => Nat.lt_of_not_le fun hx =>
      ((St3.congr SE).vbo x q hx).2 (mem_elsV_GS.mpr (Or.inr h))
    bt := fun e he t ht => (St3.congr SE).tgt e (List.mem_cons_of_mem _ he) t ht
    sB := fun o c hc => by
      have h := St3.softLt hc
      exact ⟨h o (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr (Or.inl rfl))),
        h _ (Or.inr (Or.inr (Or.inr rfl)))⟩
    rcB := fun z => ⟨fun h => hrcV z (mem_elsV_GS.mpr (Or.inr h)), (hrc.2.2 z).2⟩ }
  have hE : ∀ e ∈ entries (mk sur fk bd), e.1 < g.bo := hL.2
  -- the marks and the apartness of the ghost form (track DF2)
  have hmk : GMark.mark γ = false := D.mk0
  have MS : MarkSub ((CGoalL.next (mk s0 fk bd) (jmp0 g.bo), [], γ) ::
      (CGoalL.next (mk s1 fk bd) (jmp0 g1.bo), [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs)
      (GS Base γ (entries (mk sur fk bd))) :=
    (markSub_kids _ _ (ofSure s0) (ofSure s1) _ _ γ _).ghostR hmk fun z hz => ⟨_, List.mem_cons_self .., hz⟩
  have hv0 : ∀ (s' : Sure S) (j : Jmp) x q,
      TW (elEs ((CGoalL.next (ofSure s') j, ([] : List (Lazy S)), γ) : GEl S Γ)) x q →
      ∃ x' q', TW (elEs ((CGoalL.next (mk s' fk bd) j, ([] : List (Lazy S)), γ) : GEl S Γ)) x' q' := fun s' j x q h => by
    rcases tw_elEs_next0.mp h with h | h
    · exact ⟨x, q, tw_elEs_next0.mpr (Or.inl h)⟩
    · rw [entries_ofSure] at h; exact absurd h tw_nil
  have AP : DFApart gs.blocks (GS Base γ (entries (mk sur fk bd))) := by
    have a1 := D3.apart.top (e' := (CGoalL.next (ofSure s0) (jmp0 g.bo), [], γ)) (fun h => h) (hv0 s0 _) (fun _ h => h)
    have a2 := (a1.perm (List.Perm.swap _ _ _)).top (e' := (CGoalL.next (ofSure s1) (jmp0 g1.bo), [], γ)) (fun h => h)
      (hv0 s1 _) (fun _ h => h)
    exact dfApart_GS.mpr (a2.perm (List.Perm.swap _ _ _))
  have F3 : FI sf Base γ rc gs.bo gs.re (entries (mk sur fk bd)) gs := {
    D := D3.congr SE MS AP
    St := St3.congr SE
    B0bo := Nat.le_refl _
    re0re := Nat.le_refl _
    rcD := by
      refine notDefd_of (g := g) hrc.2.1 fun k b d hb' hd hu => ?_
      rw [hbl] at hb'
      simp only [fsBlocks] at hb'
      rw [hcd, c2, c1] at hu
      rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
      · simp [blockDefs] at hd
      rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
      · simp [blockDefs] at hd
      rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
      · simp only [blockDefs, List.filterMap_nil, List.append_nil] at hd
        have hv : d ∈ elsV ((CGoalL.next (mk sur fk bd) th, R, γ) :: Gs) th.there := by
          rw [mem_elsV_cons, elEs_next]
          exact Or.inl ⟨_, List.mem_append_left _ (List.mem_cons_self ..), rfl, hd⟩
        have h1 : unproxy g.cond d = d := D.unp d (Or.inr ⟨_, Or.inl hv⟩)
        rw [h1] at hu
        subst hu
        exact absurd hv (hrc.2.2 _).1
      · rw [bl2, bl1] at hb'
        exact hu ▸ defd_unpM_of (defd_iff.mpr ⟨k, b, hb', hd⟩)
    rcV := fun z h => hrcV z (mem_elsV_GS.mpr (Or.inl h))
    cd := fun r w l h => by
      rw [hcd, c2, c1] at h
      exact Or.inr (Nat.lt_of_lt_of_le (St.cond r w l h) hreg)
    hi := fun x q hx ⟨e, he, h1, _⟩ => by have := hE e he; omega }
  have hOk : EOk sf gs.bo (entries (mk sur fk bd)) := fun e he =>
    ⟨by have := hE e he; omega, hok e he⟩
  -- the loop
  obtain ⟨F4, Fr4, -⟩ := fi_forkForks C fk (bondEntries bd) gs g4 _ (F3.congr (by twq))
    (fun e he => hOk e (by simp [entries, he])) e4
  obtain ⟨F5, Fr5, -⟩ := fi_forkBonds C bd (forkEntries f0 ++ forkEntries f1) g4 g5 _ (F4.congr (by twq))
    (fun e he => hOk e (by simp [entries, he])) e5
  dsimp only at F5
  -- the ghost read back
  have SE5 : StackEq (GS Base γ (bondEntries b0 ++ bondEntries b1 ++ (forkEntries f0 ++ forkEntries f1)))
      ((CGoalL.next (mk s0 f0 b0) (jmp0 g.bo), [], γ) :: (CGoalL.next (mk s1 f1 b1) (jmp0 g1.bo), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) := {
    tw := fun z r => by
      rw [mem_elsV_GS, mem_elsV_next0, mem_elsV_next0, mem_elsV_next0, mem_elsV_next0]
      simp only [entries_ofSure, tw_nil, entries, tw_append, sure_ofSure, Lazy.sure_mk, false_or, or_false, or_assoc, or_comm, or_left_comm,
        or_self, or_self_left]
    tg := fun t => by
      rw [tgts_GS]
      simp only [Base, List.mem_cons, or_and_right, exists_or, exists_eq_left, gTgts] }
  -- the marks and the apartness read back (track DF2): no block jumps to the kids' labels
  have MS5 : MarkSub (GS Base γ (bondEntries b0 ++ bondEntries b1 ++ (forkEntries f0 ++ forkEntries f1)))
      ((CGoalL.next (mk s0 f0 b0) (jmp0 g.bo), [], γ) :: (CGoalL.next (mk s1 f1 b1) (jmp0 g1.bo), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) :=
    (markSub_kids (ofSure s0) (ofSure s1) _ _ _ _ γ _).ghostL (fun _ h => by cases h; exact hmk)
  have hT : ∀ a ∈ ((CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs : List (GEl S Γ)), ∀ t ∈ gTgts a.1, t < g.bo :=
    fun a ha t ht => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact St.tgt _ (List.mem_cons_self ..) t ht
      · exact St.tgt a (List.mem_cons_of_mem _ ha) t ht
  have b4 := Fr4.bo
  have nj : ∀ r, r = g.bo ∨ r = g1.bo → ∀ k b (j : Jmp), HoonMap.get g5.blocks k = some b → j ∈ getJmps b.fin →
      j.there ≠ r := fun r hr =>
    FFr.nj Fr5 (FFr.nj Fr4 (fun k b j hb' hj he => by
      rw [hbl] at hb'
      simp only [fsBlocks] at hb'
      rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
      · simp only [getJmps, List.mem_singleton] at hj; subst hj; dsimp only at he; omega
      rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
      · simp only [getJmps, List.mem_singleton] at hj; subst hj; dsimp only at he; omega
      rcases get_put_cases hb' with ⟨rfl, rfl⟩ | ⟨-, hb'⟩
      · simp only [getJmps, List.mem_singleton] at hj; subst hj
        have := hT _ (List.mem_cons_self ..) th.there (by simp [gTgts])
        simp only [jmp0] at he; omega
      · rw [bl2, bl1] at hb'
        have := St.jmp k b j hb' hj
        dsimp only at this; omega) (by omega) id) (by omega) id
  have AP5 : DFApart g5.blocks ((CGoalL.next (mk s0 f0 b0) (jmp0 g.bo), [], γ) ::
      (CGoalL.next (mk s1 f1 b1) (jmp0 g1.bo), [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) := by
    have a0 : DFApart g5.blocks Base := dfApart_GS.mp F5.D.apart
    have a1 := DFApart.topFresh (e' := (CGoalL.next (mk s0 f0 b0) (jmp0 g.bo), [], γ)) a0 (fun h => h) (fun _ h => h)
      (fun a ha t ht x hx hr => by
        have hx' : x = g.bo := by simpa [gTgts, jmp0] using hx
        subst hx'
        have h1 := rFrom_eq_of_nj (nj g.bo (Or.inl rfl)) hr
        rcases List.mem_cons.mp ha with rfl | ha
        · have ht' : t = g1.bo := by simpa [gTgts, jmp0] using ht
          omega
        · have := hT a ha t ht; omega)
    have a2 := DFApart.topFresh (e' := (CGoalL.next (mk s1 f1 b1) (jmp0 g1.bo), [], γ)) (a1.perm (List.Perm.swap _ _ _))
      (fun h => h) (fun _ h => h)
      (fun a ha t ht x hx hr => by
        have hx' : x = g1.bo := by simpa [gTgts, jmp0] using hx
        subst hx'
        have h1 := rFrom_eq_of_nj (nj g1.bo (Or.inr rfl)) hr
        rcases List.mem_cons.mp ha with rfl | ha
        · have ht' : t = g.bo := by simpa [gTgts, jmp0] using ht
          omega
        · have := hT a ha t ht; omega)
    exact a2.perm (List.Perm.swap _ _ _)
  exact ⟨F5.D.congr SE5 MS5 AP5, F5.St.congr SE5⟩

#check @tw_cons
#check @tw_append
#check @elEs_ghEl
#check @mem_elsV_GS
#check @stackEq_GS
#check @dfApart_GS
#check @markSub_GS
#check @MarkSub.ghostR
#check @MarkSub.ghostL
#check @markSub_kids
#check @rFrom_eq_of_nj
#check @tw_elEs_next0
#check @FC
#check @FI
#check @FI.congr
#check @Iso
#check @FFr
#check @FFr.trans
#check @FFr.mono
#check @FFr.get
#check @FFr.iso
#check @notDefd_of
#check @liftS_mk
#check @fi_same
#check @fi_proxy
#check @fi_forkSure
#check @fi_brz
#check @fi_island
#check @oo_full
#check @copyTag_full
#check @TWL
#check @FI.twl
#check @FFr.nj
#check @mem_bondCons
#check @mem_forkCons
#check @EOk
#check @LoopP
#check @ForksP
#check @BondsP
#check @fi_loopStep
#check @fi_forksNil
#check @fi_forksCons
#check @fi_bondsNil
#check @fi_bondsCons
#check @fi_forkLoop
#check @fi_forkForks
#check @fi_forkBonds
#print axioms fi_forkLoop
#check @mem_elsV_next0
#check @dfGS_fork
#print axioms dfGS_fork
