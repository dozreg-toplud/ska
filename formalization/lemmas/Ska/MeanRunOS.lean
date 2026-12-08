import lemmas.Ska.RunFamProd
import lemmas.Ska.MeanRunCopy

/-!
# The cross-tree clause `OS` (track W28o)

W28n's `CopyOneSide` (no two trees non-quiet at a live `%mean` key whose root no op defines and its own
`req` does not have) as a THIRD goal-stack family, over ALL the trees of the stack at once (`OS`):
* the clause per element is not enough: `+sect` and `join` make one rider of the two branch elements'
  trees, which no clause of either element relates to the riders below them; across the whole stack it is
  kept by them (the joined tree's entries are the two trees');
* EXECUTED (scratch, `scratch-2026-12-07/track-w28/w28o/OSRun*.lean`, a stack-aware copy of
  `RawStRunCheck.runGates` with `sixNextLCS` and `callLS` inlined, so that every rider inside them is
  seen): before and after every sub-run and at every `+copy` / `+copy-all`, on `MeanForkCheck`'s witnesses
  (396 runs, `sndS` and `sndN`) and on the registered corpus (483 compiles): NOTHING FAILS, per element and
  over the whole stack; without the root guard it fails at 208 of 396 runs (the guard is needed).
* **`gFam_OS`** (the seven laws: the clause reads the trees of the stack as one list, a permutation, a
  bunt or tree-less goal adds nothing), **`os_blind`**, `os_gen0`;
* **`mo_same`**: the steps that keep the stack, with `MI` (a neutral step keeps every op definition only
  from `MI`'s `LabLt`: `TieGrow`);
* **`os_copy`**, **`mo_copyAll`**, **`os_hCopy`** (`CopyOneSide` of a merge's trees from `OS`: W28n's `hCopy`);
  `os_hop`, `os_drop`, `os_pastFork`, `os_forl` (W28o's `os_tail` is `os_freshTop` of `MeanRunStep.lean` since W28p) (the stack's lazies kept, a tree dropped or made
  bunt, or a rider whose entries are old or bunt).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The clause -/

/-- The tree of a goal (a `%next` goal's). -/
def gLaz : CGoalL S → List (Lazy S)
  | CGoalL.next laz _ => [laz]
  | _ => []

/-- **The trees of a stack element**: the goal's tree and the riders. -/
def elTrees {Γ : Type} (e : GEl S Γ) : List (Lazy S) := gLaz e.1 ++ e.2.1

/-- **The within-tree clause** (track W28q): at every live `%mean` key `k` (as in `CopyOneSide`), no two
entries of `E` are non-quiet at `k`.  `OS` relates DIFFERENT trees only; `+split` and `+leap` cut one tree
into two, so they read this clause of the tree they cut.  EXECUTED (scratch `w28q/OSRun8L.lean`, mode 8:
over the entries of ALL the trees of the stack, flattened, before and after every sub-run, at every
`+copy` / `+copy-all` and at every `+leap`'s input): `MeanForkCheck`'s 396 witnesses (`sndS`, `sndN`) and
the registered corpus (483 compiles): nothing fails; 320 of the 396 runs have a non-quiet entry at a live
key (mode 12), so the clause is not vacuous there (the corpus has none). -/
def OneSideIn (s : GenSf Map) (E : List (Nat × Lazy S)) : Prop :=
  ∀ k c, HoonMap.get s.soft k = some c → c.kin = 2 → c.head ≠ k → ∀ r, NRoot c.ned r → ¬ OpDefd s.g.blocks r →
    r ∉ reqRegsC c → E.Pairwise fun l m => l.1 = k → m.1 = k → Quiet l.2.sure ∨ Quiet m.2.sure

/-- **The clause of a list of trees** (track W28r): no two trees non-quiet at a live key (`CopyOneSide`), and
no two entries of one tree (`OneSideIn` of each tree's entries). -/
def AllOneSide (s : GenSf Map) (L : List (Lazy S)) : Prop := CopyOneSide s L ∧ ∀ t ∈ L, OneSideIn s (entries t)

/-- **`OS`**: the clause of all the trees of the stack, as one list (track W28r: with each tree's
`OneSideIn`, so `+split` and `+leap` read it from `OS`). -/
def OS {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop := AllOneSide s (Gs.flatMap elTrees)

theorem elTrees_next {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) :
    elTrees ((CGoalL.next laz th, R, γ) : GEl S Γ) = laz :: R := rfl

theorem os_cons {Γ : Type} {e : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} :
    OS (e :: Gs) s = AllOneSide s (elTrees e ++ Gs.flatMap elTrees) := by
  unfold OS; rw [List.flatMap_cons]

/-! ## Moves of the list -/

theorem oneSide_symm {k : Nat} {a b : Lazy S}
    (h : ∀ l ∈ entries a, ∀ m ∈ entries b, l.1 = k → m.1 = k → Quiet l.2.sure ∨ Quiet m.2.sure) :
    ∀ l ∈ entries b, ∀ m ∈ entries a, l.1 = k → m.1 = k → Quiet l.2.sure ∨ Quiet m.2.sure :=
  fun l hl m hm hl' hm' => (h m hm l hl hm' hl').symm

theorem copyOneSide_perm {s : GenSf Map} {L L' : List (Lazy S)} (h : CopyOneSide s L) (hp : L.Perm L') :
    CopyOneSide s L' :=
  fun k c hc hkin hh r hr hnd hnq => (h k c hc hkin hh r hr hnd hnq).perm hp oneSide_symm

theorem copyOneSide_sublist {s : GenSf Map} {L L' : List (Lazy S)} (h : CopyOneSide s L) (hs : L'.Sublist L) :
    CopyOneSide s L' :=
  fun k c hc hkin hh r hr hnd hnq => (h k c hc hkin hh r hr hnd hnq).sublist hs

/-- **Trees whose every entry is at a label no live key is at may be added** (track W28p, was W28o's
`copyOneSide_append_nil` over trees with no entry: the instance `notLive_nil`). -/
theorem copyOneSide_append {s : GenSf Map} {L : List (Lazy S)} :
    ∀ {A : List (Lazy S)}, (∀ t ∈ A, ∀ l ∈ entries t, NotLive s l.1) → CopyOneSide s L → CopyOneSide s (A ++ L)
  | [], _, h => h
  | t :: A, hA, h => fun k c hc hkin hh r hr hnd hnq => List.Pairwise.cons
      (fun b _ l hl _ _ hlk _ => (hA t (List.mem_cons_self ..) l hl c (by rw [hlk]; exact hc) hkin (by rw [hlk]; exact hh)
        r hr).elim (fun d => absurd d hnd) fun q => absurd q hnq)
      (copyOneSide_append (fun u hu => hA u (List.mem_cons_of_mem _ hu)) h k c hc hkin hh r hr hnd hnq)

theorem notLive_nil {s : GenSf Map} {t : Lazy S} (h : entries t = []) : ∀ l ∈ entries t, NotLive s l.1 :=
  fun l hl => by rw [h] at hl; cases hl

/-- **The state may grow**: the same soft map, every op definition kept. -/
theorem copyOneSide_grow {s s' : GenSf Map} {L : List (Lazy S)} (h : CopyOneSide s L) (hs : SoftMono s.soft s'.soft)
    (ho : ∀ r, OpDefd s.g.blocks r → OpDefd s'.g.blocks r) : CopyOneSide s' L :=
  fun k c hc hkin hh r hr hnd hnq => by
    obtain ⟨c0, h0, ek, eh, en, er⟩ := hs k c hc
    exact h k c0 h0 (ek.symm.trans hkin) (fun e => hh (eh.trans e)) r (by rw [← en]; exact hr) (fun d => hnd (ho r d))
      fun q => hnq (reqRegsC_mono er q)

/-- **`+soft-new`**: the new entry's head is its key. -/
theorem copyOneSide_new {s : GenSf Map} {L : List (Lazy S)} {o : Nat} {c : SoftCall} (hh : c.head = o)
    (h : CopyOneSide s L) : CopyOneSide (⟨s.g, HoonMap.put s.soft o c⟩ : GenSf Map) L := by
  intro k c' hk hkin hh' r hr hnd hnq
  simp only [HoonMap.get_put] at hk
  split at hk
  · rename_i e1; cases hk; exact absurd (hh.trans e1.symm) hh'
  · exact h k c' hk hkin hh' r hr hnd hnq

/-- One element of a pairwise list replaced by one that is related to everything it was. -/
theorem pairwise_replace {α : Type} {R : α → α → Prop} {t t' : α} (hs : ∀ {x y}, R x y → R y x)
    (h : ∀ b, R t b → R t' b) : ∀ (A : List α) {B : List α}, (A ++ t :: B).Pairwise R → (A ++ t' :: B).Pairwise R
  | [], B, P => by
    rw [List.nil_append, List.pairwise_cons] at P ⊢
    exact ⟨fun b hb => h b (P.1 b hb), P.2⟩
  | a :: A, B, P => by
    rw [List.cons_append, List.pairwise_cons] at P ⊢
    refine ⟨fun b hb => ?_, pairwise_replace hs h A P.2⟩
    rcases List.mem_append.mp hb with hb | hb
    · exact P.1 b (List.mem_append_left _ hb)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hs (h a (hs (P.1 t (List.mem_append_right _ (List.mem_cons_self ..)))))
    · exact P.1 b (List.mem_append_right _ (List.mem_cons_of_mem _ hb))

/-- **A tree replaced by one whose entries are quiet, at a label no live key is at, or at the label of an old
entry and quiet when it is** (track W28p: was "old" for the last and "no moved entry keyed there" for the
second; `l0 = l` and `MI.notLive_fresh` are those instances). -/
theorem copyOneSide_replace {s : GenSf Map} {A B : List (Lazy S)} {t t' : Lazy S} (h : CopyOneSide s (A ++ t :: B))
    (hv : ∀ l ∈ entries t', (∃ l0 ∈ entries t, l0.1 = l.1 ∧ (Quiet l0.2.sure → Quiet l.2.sure)) ∨ Quiet l.2.sure ∨
      NotLive s l.1) :
    CopyOneSide s (A ++ t' :: B) := by
  intro k c hc hkin hh r hr hnd hnq
  refine pairwise_replace oneSide_symm (fun b hb l hl m hm hlk hmk => ?_) A (h k c hc hkin hh r hr hnd hnq)
  rcases hv l hl with ⟨l0, h0, e0, q0⟩ | h1 | h1
  · exact (hb l0 h0 m hm (e0.trans hlk) hmk).imp_left q0
  · exact Or.inl h1
  · exact (h1 c (by rw [hlk]; exact hc) hkin (by rw [hlk]; exact hh) r hr).elim (fun d => absurd d hnd)
      fun q => absurd q hnq

theorem quiet_bunt : Quiet (Sure.bunt : Sure S) := ⟨rfl, toList_empty⟩

/-! ## The within-tree clause and the clause of a list of trees (track W28r) -/

theorem oneSideIn_grow {s s' : GenSf Map} {E : List (Nat × Lazy S)} (h : OneSideIn s E) (hs : SoftMono s.soft s'.soft)
    (ho : ∀ r, OpDefd s.g.blocks r → OpDefd s'.g.blocks r) : OneSideIn s' E :=
  fun k c hc hkin hh r hr hnd hnq => by
    obtain ⟨c0, h0, ek, eh, en, er⟩ := hs k c hc
    exact h k c0 h0 (ek.symm.trans hkin) (fun e => hh (eh.trans e)) r (by rw [← en]; exact hr) (fun d => hnd (ho r d))
      fun q => hnq (reqRegsC_mono er q)

theorem oneSideIn_new {s : GenSf Map} {E : List (Nat × Lazy S)} {o : Nat} {c : SoftCall} (hh : c.head = o)
    (h : OneSideIn s E) : OneSideIn (⟨s.g, HoonMap.put s.soft o c⟩ : GenSf Map) E := by
  intro k c' hk hkin hh' r hr hnd hnq
  simp only [HoonMap.get_put] at hk
  split at hk
  · rename_i e1; cases hk; exact absurd (hh.trans e1.symm) hh'
  · exact h k c' hk hkin hh' r hr hnd hnq

theorem oneSideIn_sublist {s : GenSf Map} {E E' : List (Nat × Lazy S)} (h : OneSideIn s E) (hs : E'.Sublist E) :
    OneSideIn s E' :=
  fun k c hc hkin hh r hr hnd hnq => (h k c hc hkin hh r hr hnd hnq).sublist hs

/-- **The within-tree clause through inserted entries that are quiet or at a label no live key is at.** -/
theorem oneSideIn_ins {s : GenSf Map} {P : Nat × Lazy S → Prop} {E E' : List (Nat × Lazy S)} (h : OneSideIn s E)
    (hi : Ins P E E') (hP : ∀ y, P y → Quiet y.2.sure ∨ NotLive s y.1) : OneSideIn s E' := by
  obtain ⟨B, hB, hp⟩ := hi
  intro k c hc hkin hh r hr hnd hnq
  have one : ∀ y ∈ B, ∀ (m : Nat × Lazy S), y.1 = k → Quiet y.2.sure := fun y hy m hk =>
    (hP y (hB y hy)).elim id fun hn => (hn c (by rw [hk]; exact hc) hkin (by rw [hk]; exact hh) r hr).elim
      (fun d => absurd d hnd) fun q => absurd q hnq
  refine List.Pairwise.perm ?_ hp.symm fun h h1 h2 => (h h2 h1).symm
  refine List.pairwise_append.mpr ⟨?_, h k c hc hkin hh r hr hnd hnq, fun y hy m _ hk _ => Or.inl (one y hy m hk)⟩
  exact List.pairwise_of_forall_mem_list fun y hy m _ hk _ => Or.inl (one y hy m hk)

theorem oneSideIn_cons {s : GenSf Map} {l : Nat × Lazy S} {E : List (Nat × Lazy S)} (hl : NotLive s l.1)
    (h : OneSideIn s E) : OneSideIn s (l :: E) :=
  oneSideIn_ins (P := fun y => NotLive s y.1) h ⟨[l], fun y hy => by rw [List.mem_singleton.mp hy]; exact hl,
    List.Perm.refl _⟩ fun _ h => Or.inr h

theorem oneSideIn_notLive {s : GenSf Map} {E : List (Nat × Lazy S)} (h : ∀ l ∈ E, NotLive s l.1) : OneSideIn s E := by
  have := oneSideIn_ins (P := fun y => NotLive s y.1) (E := []) (E' := E) (fun k c _ _ _ _ _ _ _ => List.Pairwise.nil)
    ⟨E, h, by rw [List.append_nil]⟩ fun _ h => Or.inr h
  exact this

theorem allOneSide_perm {s : GenSf Map} {L L' : List (Lazy S)} (h : AllOneSide s L) (hp : L.Perm L') : AllOneSide s L' :=
  ⟨copyOneSide_perm h.1 hp, fun t ht => h.2 t (hp.mem_iff.mpr ht)⟩

theorem allOneSide_sublist {s : GenSf Map} {L L' : List (Lazy S)} (h : AllOneSide s L) (hs : L'.Sublist L) :
    AllOneSide s L' :=
  ⟨copyOneSide_sublist h.1 hs, fun t ht => h.2 t (hs.subset ht)⟩

theorem allOneSide_append {s : GenSf Map} {L A : List (Lazy S)} (hA : ∀ t ∈ A, ∀ l ∈ entries t, NotLive s l.1)
    (h : AllOneSide s L) : AllOneSide s (A ++ L) :=
  ⟨copyOneSide_append hA h.1, fun t ht => (List.mem_append.mp ht).elim (fun ht => oneSideIn_notLive (hA t ht)) (h.2 t)⟩

theorem allOneSide_grow {s s' : GenSf Map} {L : List (Lazy S)} (h : AllOneSide s L) (hs : SoftMono s.soft s'.soft)
    (ho : ∀ r, OpDefd s.g.blocks r → OpDefd s'.g.blocks r) : AllOneSide s' L :=
  ⟨copyOneSide_grow h.1 hs ho, fun t ht => oneSideIn_grow (h.2 t ht) hs ho⟩

theorem allOneSide_new {s : GenSf Map} {L : List (Lazy S)} {o : Nat} {c : SoftCall} (hh : c.head = o)
    (h : AllOneSide s L) : AllOneSide (⟨s.g, HoonMap.put s.soft o c⟩ : GenSf Map) L :=
  ⟨copyOneSide_new hh h.1, fun t ht => oneSideIn_new hh (h.2 t ht)⟩

/-- **A tree replaced** (`copyOneSide_replace`), with the new tree's own clause. -/
theorem allOneSide_replace {s : GenSf Map} {A B : List (Lazy S)} {t t' : Lazy S} (h : AllOneSide s (A ++ t :: B))
    (hv : ∀ l ∈ entries t', (∃ l0 ∈ entries t, l0.1 = l.1 ∧ (Quiet l0.2.sure → Quiet l.2.sure)) ∨ Quiet l.2.sure ∨
      NotLive s l.1) (hw : OneSideIn s (entries t')) :
    AllOneSide s (A ++ t' :: B) :=
  ⟨copyOneSide_replace h.1 hv, fun u hu => by
    rcases List.mem_append.mp hu with hu | hu
    · exact h.2 u (List.mem_append_left _ hu)
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hw
    · exact h.2 u (List.mem_append_right _ (List.mem_cons_of_mem _ hu))⟩

/-- **A tree replaced by one with inserted entries** (`Ins`; the wraps and `+past-fork`): an inserted entry is
quiet or at a label no live key is at. -/
theorem allOneSide_ins {s : GenSf Map} {A B : List (Lazy S)} {t t' : Lazy S} {P : Nat × Lazy S → Prop}
    (h : AllOneSide s (A ++ t :: B)) (hi : Ins P (entries t) (entries t'))
    (hP : ∀ y, P y → Quiet y.2.sure ∨ NotLive s y.1) : AllOneSide s (A ++ t' :: B) :=
  allOneSide_replace h (fun l hl => (hi.mem l hl).elim (fun h => Or.inl ⟨l, h, rfl, id⟩) fun hp => Or.inr (hP l hp))
    (oneSideIn_ins (h.2 t (List.mem_append_right _ (List.mem_cons_self ..))) hi hP)


/-- **A tree cut into two halves at `OS`** (track W28q, the shared part of `+split` and of `+leap`'s cuts):
by the cut's trace, at every key live after the cut the two halves are apart from each other and from the
other trees, and each is apart within itself, where the tree was apart from the others (`hC`) and within
itself (`hW`).  Asked per node at a live key `k` (`hn`): a quiet source makes quiet halves, and one of the
halves is quiet; and the root's label `t0` is not `k`.  The state may grow (`+split` defines ops). -/
theorem copyOneSide_cut {s s' : GenSf Map} {N : WNode S → Prop} {t0 : Nat} {a h t : Lazy S} {L : List (Lazy S)}
    (hs : s'.soft = s.soft) (ho : ∀ r, OpDefd s.g.blocks r → OpDefd s'.g.blocks r)
    (W : WTrace N ((t0, a) :: entries a) ((t0, h) :: entries h) ((t0, t) :: entries t))
    (hC : CopyOneSide s (a :: L)) (hW : OneSideIn s (entries a))
    (hn : ∀ k c, HoonMap.get s.soft k = some c → c.kin = 2 → c.head ≠ k → ∀ r, NRoot c.ned r →
      ¬ OpDefd s'.g.blocks r → r ∉ reqRegsC c → k ≠ t0 ∧ ∀ u : WNode S, N u →
      (u.lab, u.src) ∈ (entries a).map labSure → u.lab = k →
      (Quiet u.src → Quiet u.sh ∧ Quiet u.st) ∧ (Quiet u.sh ∨ Quiet u.st)) :
    CopyOneSide s' (h :: t :: L) ∧ OneSideIn s' (entries h) ∧ OneSideIn s' (entries t) := by
  have key : ∀ k c, HoonMap.get s'.soft k = some c → c.kin = 2 → c.head ≠ k → ∀ r, NRoot c.ned r →
      ¬ OpDefd s'.g.blocks r → r ∉ reqRegsC c →
      (h :: t :: L).Pairwise (fun x y => ∀ l ∈ entries x, ∀ m ∈ entries y, l.1 = k → m.1 = k →
        Quiet l.2.sure ∨ Quiet m.2.sure) ∧
      (entries h).Pairwise (fun l m => l.1 = k → m.1 = k → Quiet l.2.sure ∨ Quiet m.2.sure) ∧
      (entries t).Pairwise (fun l m => l.1 = k → m.1 = k → Quiet l.2.sure ∨ Quiet m.2.sure) := by
    intro k c hc hkin hhk r hr hnd hnq
    rw [hs] at hc
    have hnd0 : ¬ OpDefd s.g.blocks r := fun d => hnd (ho r d)
    have P := hC k c hc hkin hhk r hr hnd0 hnq
    have Wn := hW k c hc hkin hhk r hr hnd0 hnq
    obtain ⟨hk, hu⟩ := hn k c hc hkin hhk r hr hnd hnq
    let C : Nat × Sure S → Nat × Sure S → Prop := fun x y => x.1 = k → y.1 = k → Quiet x.2 ∨ Quiet y.2
    have hsC : ∀ {x y}, C x y → C y x := fun hxy h1 h2 => (hxy h2 h1).symm
    have W' := W.withSrc
    have memA : ∀ u : WNode S, (u.lab, u.src) ∈ ((t0, a) :: entries a).map labSure → u.lab = k →
        (u.lab, u.src) ∈ (entries a).map labSure := by
      intro u hm hl
      rw [List.map_cons, List.mem_cons] at hm
      rcases hm with hm | hm
      · simp only [labSure, Prod.mk.injEq] at hm; exact absurd (hl.symm.trans hm.1) hk
      · exact hm
    have hL : (((t0, a) :: entries a).map labSure).Pairwise C := by
      rw [List.pairwise_map, List.pairwise_cons]
      exact ⟨fun _ _ e => absurd e (Ne.symm hk), Wn⟩
    have hh : ∀ u : WNode S, (N u ∧ (u.lab, u.src) ∈ ((t0, a) :: entries a).map labSure) →
        ∀ b, C (u.lab, u.src) b → C (u.lab, u.sh) b ∧ C (u.lab, u.st) b :=
      fun u ⟨nu, hm⟩ b hb => ⟨fun h1 h2 => (hb h1 h2).imp_left fun q => ((hu u nu (memA u hm h1) h1).1 q).1,
        fun h1 h2 => (hb h1 h2).imp_left fun q => ((hu u nu (memA u hm h1) h1).1 q).2⟩
    have X := W'.cross C hsC hL (fun u ⟨nu, hm⟩ h1 _ => (hu u nu (memA u hm h1) h1).2) hh
    have Y := W'.within C hsC hL hh
    have Z := W'.source (fun lab src sh => lab = k → Quiet src → Quiet sh) fun u ⟨nu, hm⟩ =>
      ⟨fun hl q => ((hu u nu (memA u hm hl) hl).1 q).1, fun hl q => ((hu u nu (memA u hm hl) hl).1 q).2⟩
    have src : ∀ x ∈ [h, t], ∀ l ∈ entries x, l.1 = k → ∃ l0 ∈ entries a, l0.1 = k ∧
        (Quiet l0.2.sure → Quiet l.2.sure) := by
      intro x hx l hl hlk
      obtain ⟨l0, h0, e0, q0⟩ := Z l (by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hl)
        · rw [List.mem_singleton] at hx; subst hx; exact List.mem_append_right _ (List.mem_cons_of_mem _ hl))
      rcases List.mem_cons.mp h0 with rfl | h0
      · exact absurd (e0.trans hlk) (Ne.symm hk)
      · exact ⟨l0, h0, e0.trans hlk, q0 hlk⟩
    obtain ⟨P1, P2⟩ := List.pairwise_cons.mp P
    have side : ∀ x ∈ [h, t], ∀ b ∈ L, ∀ l ∈ entries x, ∀ m ∈ entries b, l.1 = k → m.1 = k →
        Quiet l.2.sure ∨ Quiet m.2.sure := by
      intro x hx b hb l hl m hm hlk hmk
      obtain ⟨l0, h0, e0, q0⟩ := src x hx l hl hlk
      exact (P1 b hb l0 h0 m hm e0 hmk).imp_left q0
    refine ⟨List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨fun b hb => side t (by simp) b hb, P2⟩⟩,
      ?_, ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact fun l hl m hm => X l (List.mem_cons_of_mem _ hl) m (List.mem_cons_of_mem _ hm)
      · exact side h (by simp) b hb
    · have Y1 := (List.pairwise_cons.mp Y.1).2
      rw [List.pairwise_map] at Y1; exact Y1
    · have Y2 := (List.pairwise_cons.mp Y.2).2
      rw [List.pairwise_map] at Y2; exact Y2
  exact ⟨fun k c hc hkin hhk r hr hnd hnq => (key k c hc hkin hhk r hr hnd hnq).1,
    fun k c hc hkin hhk r hr hnd hnq => (key k c hc hkin hhk r hr hnd hnq).2.1,
    fun k c hc hkin hhk r hr hnd hnq => (key k c hc hkin hhk r hr hnd hnq).2.2⟩

/-! ## The laws -/

/-- **`OS` meets the seven laws** (`GFam`): it reads the trees of the stack as one list. -/
theorem gFam_OS {Γ : Type} : GFam (S := S) (Γ := Γ) (OS (Map := Map)) where
  perm s hp h := allOneSide_perm h (hp.flatMap_right elTrees)
  swap {a b th R γ Gs} s h := by
    rw [os_cons, elTrees_next] at h ⊢
    exact allOneSide_perm h (List.Perm.append_right _ (List.Perm.swap b a R))
  shelve {a th R γ Gs} s h := by
    rw [os_cons, elTrees_next] at h ⊢
    exact allOneSide_append (A := [ofSure Sure.bunt]) (fun t ht => by
      rw [List.mem_singleton] at ht; rw [ht]; exact notLive_nil (entries_ofSure _)) h
  dup0 {G R γ Gs} s hG h := by
    have hg : gLaz G = [] := by
      cases G with
      | next laz th => exact absurd rfl (hG laz th)
      | pick _ _ => rfl
      | done => rfl
    unfold OS at h ⊢
    simpa [List.flatMap_cons, elTrees, hg] using h
  enter {g R γ0 Gs} s h := ⟨γ0, by unfold OS at h ⊢; simpa [List.flatMap_cons, elTrees, gLaz] using h⟩
  leave {x R γ γ0 Gs} s h := by unfold OS at h ⊢; simpa [List.flatMap_cons, elTrees, gLaz] using h
  reset {g R γ Gs} s h := ⟨γ, h⟩

/-- **`OS` does not read the ghost.** -/
theorem os_blind {Γ : Type} : GBlind (S := S) (Γ := Γ) (OS (Map := Map)) := by
  intro g R γ γ' Gs s h
  rw [os_cons] at h ⊢
  exact h

/-- **`OS` where the run starts** (the empty soft map). -/
theorem os_gen0 {Γ : Type} (Gs : List (GEl S Γ)) : OS (Map := Map) Gs (GenSf.ofGen (gen0 : Comp.Gen Map)) :=
  ⟨fun k c hc => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hc,
    fun _ _ k c hc => by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hc⟩

/-! ## The steps that keep the stack (with `MI`) -/

/-- **The state bundle of `MI` with `OS`**: a neutral step keeps every op definition (`TieGrow` from `MI`'s
`LabLt`) and the soft map; `+soft-new`'s entry is keyed at its head.  Track C9s: at any switch `Nw` (at `true`
no `+soft-new` is asked here). -/
theorem mo_same {Γ : Type} (Gs : List (GEl S Γ)) {Nw : Bool} :
    KUStepsIS S Map (AndI (MI (Map := Map)) OS Gs) (fun _ => []) (fun _ m => NCR m) False Nw where
  neutral := fun hm hr s x s' p e D _ => by
    unfold liftS at e
    obtain ⟨⟨a, g'⟩, e', h'⟩ := Option.map_eq_some_iff.mp e
    cases h'
    exact ⟨mi_neutral hm.1.fnj hm.1.tg e' D.1, allOneSide_grow D.2 (.refl _) (hm.1.tg s.g a g' D.1.lab e').ops⟩
  forl := False.elim
  ask := False.elim
  new := fun _ _ _ hc hh D => by
    cases Nw
    · exact ⟨mi_new hc hh D.1, allOneSide_new hh D.2⟩
    · exact False.elim hc
  move := False.elim
  pot := softPot_nil

/-! ## The merges -/

/-- **The merged tree is apart within itself** (track W28r): by the merge's trace (`trace_copyLazyL`, each
source entry used once) from the two trees apart within themselves (`ha`, `hb`) and from each other (`hC`);
the roots are at the fresh `bo`, where no live key is (`MI.klt`). -/
theorem oneSideIn_copy {Γ : Type} {first : NextL S} {second : Lazy S} {R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} (hn : NoA first.th) {s : GenSf Map} {x : NextL S} {s' : GenSf Map}
    (e : liftS (copyL first second) s = some (x, s')) (D : MI ((first.goal, second :: R, γ) :: Gs) s)
    (hC : CopyOneSide s [first.laz, second]) (ha : OneSideIn s (entries first.laz)) (hb : OneSideIn s (entries second))
    (hU : LabUniq first.laz ∧ LabUniq second) : OneSideIn s' (entries x.laz) := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have T := (nc_copyL first second hn).tg s.g x g' D.lab e'
  have e2 := e'
  unfold copyL at e2
  obtain ⟨o, g1, ho, e2⟩ := bind_some e2
  obtain ⟨laz, g2, hc, e2⟩ := bind_some e2
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, hg⟩ := e2
  rw [hg] at hc
  rw [emit_apply] at ho
  simp only [Option.some.injEq, Prod.mk.injEq] at ho
  obtain ⟨rfl, rfl⟩ := ho
  have J := trace_copyLazyL s.g.bo first.laz second _ _ _ hU.1 hU.2 hc
  intro k c hc' hkin hh r hr hnd hnq
  have hk : k ≠ s.g.bo := fun h => absurd (D.klt k c hc' hh) (by rw [h]; exact Nat.lt_irrefl _)
  have nd : ¬ OpDefd s.g.blocks r := fun h => hnd (T.ops r h)
  have root : ∀ (l : Lazy S) (E : List (Nat × Lazy S)),
      E.Pairwise (fun l m => l.1 = k → m.1 = k → Quiet l.2.sure ∨ Quiet m.2.sure) →
      ((s.g.bo, l) :: E).Pairwise (fun l m => l.1 = k → m.1 = k → Quiet l.2.sure ∨ Quiet m.2.sure) :=
    fun l E h => List.pairwise_cons.mpr ⟨fun m _ h1 _ => absurd h1.symm hk, h⟩
  have P := (List.pairwise_cons.mp (hC k c hc' hkin hh r hr nd hnq)).1 second (List.mem_cons_self ..)
  have W := JTrace.pairwise (Q := Quiet) (fun _ _ _ hj q1 q2 => quiet_join q1 q2 hj) J
    (root _ _ (ha k c hc' hkin hh r hr nd hnq)) (root _ _ (hb k c hc' hkin hh r hr nd hnq)) fun l hl m hm hlk hmk => by
      rcases List.mem_cons.mp hl with rfl | hl
      · exact absurd hlk.symm hk
      rcases List.mem_cons.mp hm with rfl | hm
      · exact absurd hmk.symm hk
      exact P l hl m hm hlk hmk
  exact (List.pairwise_cons.mp W).2

/-- **`OS` after a `+copy`** (`copyOneSide_copy` at the merged tree and all the other trees of the stack;
track W28r: the merged tree's own clause, `oneSideIn_copy`; the two trees are `LabUniq`, the step's pre). -/
theorem os_copy {Γ : Type} (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA first.th) (hU : LabUniq first.laz ∧ LabUniq second) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : liftS (copyL first second) s = some (x, s'))
    (D : MI ((first.goal, second :: R, γ) :: Gs) s) (O : OS ((first.goal, second :: R, γ) :: Gs) s) :
    OS ((x.goal, R, γ) :: Gs) s' := by
  rw [os_cons] at O ⊢
  have O' : AllOneSide s (first.laz :: second :: (R ++ Gs.flatMap elTrees)) := by
    simpa [NextL.goal, elTrees, gLaz] using O
  have hC2 : CopyOneSide s [first.laz, second] :=
    copyOneSide_sublist O'.1 (((List.nil_sublist _).cons_cons second).cons_cons first.laz)
  have h := copyOneSide_copy (rest := R ++ Gs.flatMap elTrees) hn e D O'.1 hU
  have hW := oneSideIn_copy hn e D hC2 (O'.2 _ (List.mem_cons_self ..))
    (O'.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hU
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have T := (nc_copyL first second hn).tg s.g x g' D.lab e'
  have A : AllOneSide (⟨g', s.soft⟩ : GenSf Map) (x.laz :: (R ++ Gs.flatMap elTrees)) := ⟨h, fun t ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hW
    · exact oneSideIn_grow (O'.2 t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))) (.refl _) T.ops⟩
  simpa [NextL.goal, elTrees, gLaz] using A

/-- **W28n's `hCopy` from `OS`**: the goal's tree and the riders a merge takes are trees of the stack. -/
theorem os_hCopy {Γ : Type} (nex : NextL S) (bys R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map)
    (O : OS ((nex.goal, bys ++ R, γ) :: Gs) s) : CopyOneSide s (nex.laz :: bys) := by
  rw [os_cons] at O
  simp only [NextL.goal, elTrees, gLaz, List.singleton_append, List.cons_append, List.append_assoc] at O
  exact copyOneSide_sublist O.1 ((List.sublist_append_left bys _).cons_cons nex.laz)

/-- **`+copy-all` keeps `MI` and `OS`** (`mi_copy` and `os_copy` at each rider). -/
theorem mo_copyAll {Γ : Type} (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    ∀ (bys : List (Lazy S)) (nex : NextL S) (s : GenSf Map) (x : NextL S) (s' : GenSf Map), NoA nex.th →
    liftS (copyAll nex bys) s = some (x, s') → MI ((nex.goal, bys ++ R, γ) :: Gs) s →
    OS ((nex.goal, bys ++ R, γ) :: Gs) s → (LabUniq nex.laz ∧ ∀ b ∈ bys, LabUniq b) →
    MI ((x.goal, R, γ) :: Gs) s' ∧ OS ((x.goal, R, γ) :: Gs) s'
  | [], nex, s, x, s', hn, e, D, O, _ => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [copyAll, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨D, O⟩
  | b :: rest, nex, s, x, s', hn, e, D, O, hU => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    rw [copyAll] at e'
    obtain ⟨nex1, g1, e1, e2⟩ := bind_some e'
    have l1 := liftS_of_some (s := s) e1
    have hC := copyOneSide_sublist (os_hCopy nex (b :: rest) R γ Gs s O) (L' := [nex.laz, b]) (by simp)
    have hU2 : LabUniq nex.laz ∧ LabUniq b := ⟨hU.1, hU.2 b (List.mem_cons_self ..)⟩
    have D1 := mi_copy nex b (rest ++ R) γ Gs hn s nex1 _ l1 D hC hU2
    have O1 := os_copy nex b (rest ++ R) γ Gs hn hU2 s nex1 _ l1 D O
    have hn1 : NoA nex1.th := by
      unfold copyL at e1
      obtain ⟨o, g3, -, e1⟩ := bind_some e1
      obtain ⟨laz, g4, -, e1⟩ := bind_some e1
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, -⟩ := e1
      exact noA_jmp0 o
    exact mo_copyAll R γ Gs rest nex1 ⟨g1, s.soft⟩ x ⟨g', s.soft⟩ hn1 (liftS_of_some e2) D1 O1
      ⟨labUniq_copyL e1 hU2.1 hU2.2, fun b' hb' => hU.2 b' (List.mem_cons_of_mem _ hb')⟩

/-! ## Steps that keep the lazies, drop a tree, or make a rider of old and bunt entries -/

/-- **`hhop` at `OS`**: the lazies are kept (a target is not read), the blocks grow. -/
theorem os_hop {Γ : Type} (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (o : Nat) (s' : GenSf Map) (e : liftS (emit b : CM Map Nat) s = some (o, s'))
    (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) (O : OS ((CGoalL.next laz th, R, γ) :: Gs) s) :
    OS ((CGoalL.next laz (jmp0 o), R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  rw [os_cons] at O ⊢
  exact allOneSide_grow O (.refl _) (tieKeep_emit_lab e' D.lab).1.ops

/-- **`hdrop` at `OS`**: the top's tree becomes bunt. -/
theorem os_drop {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map)
    (O : OS ((CGoalL.next laz th, R, γ) :: Gs) s) : OS ((CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s := by
  rw [os_cons, elTrees_next] at O ⊢
  exact allOneSide_append (A := [ofSure Sure.bunt]) (fun t ht => by
    rw [List.mem_singleton] at ht; rw [ht]; exact notLive_nil (entries_ofSure _))
    (allOneSide_sublist O (List.sublist_cons_self _ _))

/-- **`+past-fork`'s wrapped forks, positionally** (track W28r): each branch under a bunt bond at its label. -/
theorem ins_forkWrap : ∀ F : List (ForkE S),
    Ins (fun e : Nat × Lazy S => e.2.sure = Sure.bunt) (forkEntries F) (forkEntries (F.map fun e =>
      ((e.1.1, mk Sure.bunt [] [(e.1.1, e.1.2)]), (e.2.1, mk Sure.bunt [] [(e.2.1, e.2.2)]))))
  | [] => Ins.refl _ _
  | ((oy, y), (on, n)) :: rest => by
    have hw : ∀ (o : Nat) (l : Lazy S), entries (mk Sure.bunt [] [(o, l)]) = (o, l) :: entries l := fun o l => by
      rw [entries_parts]; simp [bondEntries, forkEntries]
    simp only [List.map_cons, forkEntries, hw]
    exact ((Ins.cons_ins (P := fun e : Nat × Lazy S => e.2.sure = Sure.bunt) rfl (Ins.refl _ ((oy, y) :: entries y))).append
      (Ins.cons_ins (P := fun e : Nat × Lazy S => e.2.sure = Sure.bunt) rfl (Ins.refl _ ((on, n) :: entries n)))).append
      (ins_forkWrap rest)

/-- **`+past-fork`'s rider, positionally** (track W28r; `pastFork_entries`' membership): the old entries and
bunt ones, up to order. -/
theorem pastFork_ins {cod : Bell → Option Bool} {laz y : Lazy S} {nom : Nomm} (hy : pastFork cod laz nom = some y) :
    Ins (fun e : Nat × Lazy S => e.2.sure = Sure.bunt) (entries laz) (entries y) := by
  unfold pastFork at hy
  cases hh : hinted cod nom with
  | none => simp [hh] at hy
  | some b =>
  cases b with
  | false =>
    simp only [hh, Option.some.injEq] at hy
    subst hy
    exact Ins.refl _ _
  | true =>
    simp only [hh, Option.some.injEq] at hy
    subst hy
    rw [entries_parts laz, entries_parts]
    exact (Ins.refl _ (bondEntries laz.bond)).append (ins_forkWrap laz.fork)

/-- **`hpastFork` at `OS`**: the first rider's entries become old or bunt ones (`pastFork_ins`). -/
theorem os_pastFork {Γ : Type} (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) (G : CGoalL S) (R : List (Lazy S))
    (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : Lazy S) (s' : GenSf Map)
    (e : liftS (liftO (pastFork cod laz nom) : CM Map (Lazy S)) s = some (x, s')) (O : OS ((G, laz :: R, γ) :: Gs) s) :
    OS ((G, x :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold liftO at e'
  obtain ⟨y, hy, e2⟩ := Option.map_eq_some_iff.mp e'
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  rw [os_cons] at O ⊢
  simp only [elTrees, List.append_assoc, List.cons_append] at O ⊢
  exact allOneSide_ins O (pastFork_ins hy) fun l hl => Or.inl (by rw [hl]; exact quiet_bunt)

/-- **`hforl` at `OS`**: three blocks, the stack kept (`forl_keep`). -/
theorem os_forl {Γ : Type} {r o : Nat} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} {x : Nat × Nat} {s' : GenSf Map} (e : liftS (Comp.forl r o : CM Map (Nat × Nat)) s = some (x, s'))
    (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) (O : OS ((CGoalL.next laz th, R, γ) :: Gs) s) :
    OS ((CGoalL.next laz th, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  exact allOneSide_grow O (.refl _) (forl_keep e' D.lab).1.ops

/-! ## A wrapped root and `+simple-next` (from `MI`'s steps: `WrapKeep`) -/

/-- **A wrapped top tree at `OS`** (`+past`, `+past-if`, `+lazy-bound`, from `mi_past`, `mi_pastIf`,
`mi_lazyBound`): its new entries are old or at the fresh `bo`, where no moved entry is keyed (`MI.klt`). -/
theorem os_wrapKeep {Γ : Type} {laz laz' : Lazy S} {th th' : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s s' : GenSf Map} (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) (O : OS ((CGoalL.next laz th, R, γ) :: Gs) s)
    (W : WrapKeep s s' laz laz') : OS ((CGoalL.next laz' th', R, γ) :: Gs) s' := by
  rw [os_cons, elTrees_next] at O ⊢
  exact allOneSide_grow (allOneSide_ins (A := []) O W.2.2 fun y h =>
    Or.inr (D.notLive_fresh (by rw [h]; exact Nat.le_refl _))) (.of_eq W.2.1) W.1.ops

/-- **`+simple-next` at `OS`** (from `mi_simpleNext`): the goal kept, or a new tree with no entry. -/
theorem os_simpleNext {Γ : Type} {goal : CGoalL S} {x : NextL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s s' : GenSf Map} (O : OS ((goal, R, γ) :: Gs) s)
    (W : TieKeep s.g s'.g ∧ s'.soft = s.soft ∧ (goal = x.goal ∨ entries x.laz = [] ∧ x.th = jmp0 s.g.bo)) :
    OS ((x.goal, R, γ) :: Gs) s' := by
  rw [os_cons] at O ⊢
  refine allOneSide_grow ?_ (.of_eq W.2.1) W.1.ops
  rcases W.2.2 with h | h
  · rw [← h]; exact O
  · show AllOneSide s ([x.laz] ++ (R ++ Gs.flatMap elTrees))
    refine allOneSide_append (fun t ht => by rw [List.mem_singleton] at ht; rw [ht]; exact notLive_nil h.1)
      (allOneSide_sublist O ?_)
    simp only [elTrees, List.append_assoc]; exact List.sublist_append_right _ _

#check @gLaz
#check @elTrees
#check @OS
#check @elTrees_next
#check @os_cons
#check @oneSide_symm
#check @copyOneSide_perm
#check @copyOneSide_sublist
#check @copyOneSide_append
#check @notLive_nil
#check @copyOneSide_grow
#check @copyOneSide_new
#check @pairwise_replace
#check @copyOneSide_replace
#check @quiet_bunt
#check @OneSideIn
#check @AllOneSide
#check @oneSideIn_grow
#check @oneSideIn_new
#check @oneSideIn_sublist
#check @oneSideIn_ins
#check @oneSideIn_cons
#check @oneSideIn_notLive
#check @allOneSide_perm
#check @allOneSide_sublist
#check @allOneSide_append
#check @allOneSide_grow
#check @allOneSide_new
#check @allOneSide_replace
#check @allOneSide_ins
#check @oneSideIn_copy
#check @ins_forkWrap
#check @pastFork_ins
#check @copyOneSide_cut
#check @gFam_OS
#check @os_blind
#check @os_gen0
#check @mo_same
#check @os_copy
#check @os_hCopy
#check @mo_copyAll
#check @os_hop
#check @os_drop
#check @os_pastFork
#check @os_forl
#check @os_wrapKeep
#check @os_simpleNext

end Raw
end SkaModel
end Formalization
