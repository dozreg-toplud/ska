import lemmas.Link.StdLib
import lemmas.Hoon.Lists
import lemmas.Hoon.ListsMore
import lemmas.Hoon.ListsSort

/-!
# Library links: the list arms of `hoon.hoon` (track LIB)

Each theorem is the November link of the arm (`lemmas/Hoon/Lists.lean`, `ListsMore.lean`, `ListsSort.lean`, over
`nock` on `listN`) moved to the form the generated layer two consumes: over `minkR`, for every trace and scry
gate, the sample in the encoder of the model's type (`listNoun f l`), the result the function the compiler's
model calls.  The context is the pill's own core (`Pill.layer2`) where the arm reads arms of it, else any noun.

An arm that takes a GATE (`+skip`, `+skim`, `+levy`, `+lien`, `+murn`): the gate is `[bp bs bc]`, its own link
is the hypothesis `hf`, over `minkR` with the trace and the scry gate quantified, asked only at the members of
the list; the test is total (`p : α → Bool`).  The call form: the list is any noun equal to an encoding.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- **`+flop`**: `List.reverse`, on a list of any encoder (`+flop` is wet: one formula for all its bells). -/
theorem flop_l2 (lib : Lib) {α : Type} (f : α → Noun) (l : List α) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C flop.battery (C (listNoun f l) layer2)) flop.battery
      = some (Tone.zero (listNoun f l.reverse)) := by
  rw [listNoun_listN, listNoun_listN, List.map_reverse]
  exact minkR_of_nock lib gul tr (flop_gate layer2 homoIn_layer2 _)

/-- A list of lists in the model's encoders is the November lemmas' list of lists. -/
theorem listNoun_listNoun {α : Type} (f : α → Noun) (ls : List (List α)) :
    listNoun (listNoun f) ls = listN ((ls.map (List.map f)).map listN) := by
  rw [listNoun_listN, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  exact listNoun_listN f l

/-- **`+zing`**: `List.flatten`. -/
theorem zing_l2 (lib : Lib) {α : Type} (f : α → Noun) (ls : List (List α)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C zing.battery (C (listNoun (listNoun f) ls) layer2)) zing.battery
      = some (Tone.zero (listNoun f ls.flatten)) := by
  rw [listNoun_listNoun, listNoun_listN, List.map_flatten]
  exact minkR_of_nock lib gul tr (zing_gate layer2 welp.arm_at _)

/-- **`+lent`**: `List.length`. -/
theorem lent_l2 (lib : Lib) {α : Type} (f : α → Noun) (l : List α) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C lent.battery (C (listNoun f l) c)) lent.battery = some (Tone.zero (A l.length)) := by
  rw [listNoun_listN]
  have h := lent_gate c (l.map f)
  rw [List.length_map] at h
  exact minkR_of_nock lib gul tr h

/-- **`+snoc`**: the item put at the end. -/
theorem snoc_l2 (lib : Lib) {α : Type} (f : α → Noun) (l : List α) (b : α) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C snoc.battery (C (C (listNoun f l) (f b)) layer2)) snoc.battery
      = some (Tone.zero (listNoun f (l ++ [b]))) := by
  rw [listNoun_listN, listNoun_listN, List.map_append]
  exact minkR_of_nock lib gul tr (snoc_gate layer2 weld.arm_at _ _)

/-- **`+rear`** of a list that is not empty (the Nock crashes on `~`, `rear_gate_nil`). -/
theorem rear_l2 (lib : Lib) {α : Type} (f : α → Noun) (l : List α) (c gul : Noun) (tr : Trace) (h : l ≠ []) :
    minkR lib gul tr (C rear.battery (C (listNoun f l) c)) rear.battery
      = some (Tone.zero (f (l.getLast h))) := by
  rw [listNoun_listN]
  have hg := rear_gate c (l.map f) (by simpa using h)
  rw [List.getLast_map] at hg
  exact minkR_of_nock lib gul tr hg

/-- **`+snip`**: `List.dropLast`. -/
theorem snip_l2 (lib : Lib) {α : Type} (f : α → Noun) (l : List α) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C snip.battery (C (listNoun f l) c)) snip.battery
      = some (Tone.zero (listNoun f l.dropLast)) := by
  rw [listNoun_listN, listNoun_listN, List.map_dropLast]
  exact minkR_of_nock lib gul tr (snip_gate c _)

/-- **`+scag`**: `List.take`. -/
theorem scag_l2 (lib : Lib) {α : Type} (f : α → Noun) (n : Nat) (l : List α) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C scag.battery (C (C (A n) (listNoun f l)) layer2)) scag.battery
      = some (Tone.zero (listNoun f (l.take n))) := by
  rw [listNoun_listN, listNoun_listN, List.map_take]
  exact minkR_of_nock lib gul tr (scag_gate layer2 decIn_below_layer2 n _)

/-- **`+slag`**: `List.drop`. -/
theorem slag_l2 (lib : Lib) {α : Type} (f : α → Noun) (n : Nat) (l : List α) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C slag.battery (C (C (A n) (listNoun f l)) layer2)) slag.battery
      = some (Tone.zero (listNoun f (l.drop n))) := by
  rw [listNoun_listN, listNoun_listN, List.map_drop]
  exact minkR_of_nock lib gul tr (slag_gate layer2 decIn_below_layer2 n _)

/-! ## The arms that take a test gate -/

/-- The test of a gate `[bp _ bc]` on a noun, read off its Nock: `&` exactly when the gate returns `0`. -/
def gateTest (bp bc y : Noun) : Bool := nock (C bp (C y bc)) bp == some (A 0)

/-- A gate with a link to a total test `p` (asked at the members of the list) has `gateTest` as its test on
the encodings, and `gateTest` is `p` there. -/
theorem gateTest_spec (lib : Lib) {α : Type} (pn : α → Noun) (p : α → Bool) {L : List α} {bp bc : Noun}
    (hf : ∀ x ∈ L, ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pn x) bc)) bp = some (Tone.zero (flag (p x)))) :
    (∀ y ∈ L.map pn, nock (C bp (C y bc)) bp = some (loob (gateTest bp bc y))) ∧
      ∀ x ∈ L, gateTest bp bc (pn x) = p x := by
  have key : ∀ x ∈ L, nock (C bp (C (pn x) bc)) bp = some (loob (p x)) ∧ gateTest bp bc (pn x) = p x := by
    intro x hx
    have hn := nock_of_minkR (hf x hx (A 0) [])
    refine ⟨hn, ?_⟩
    unfold gateTest
    rw [hn]
    cases p x <;> simp [flag]
  refine ⟨?_, fun x hx => (key x hx).2⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rw [(key x hx).2]
  exact (key x hx).1

/-- A filter of the encodings by a test that is `q` on them is the encoding of the filter by `q`. -/
theorem filter_gateTest {α : Type} (pn : α → Noun) (q : α → Bool) (t : Noun → Bool) (L : List α)
    (h : ∀ x ∈ L, t (pn x) = q x) :
    (L.map pn).filter t = (L.filter q).map pn := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ih' := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.filter_cons, hx, ih']
    cases q x <;> simp

/-- **`+skim`** with a gate whose test is `p`: `List.filter p`. -/
theorem skim_l2 (lib : Lib) {α : Type} (pn : α → Noun) (p : α → Bool) {L : List α} {xl bp bs bc c : Noun}
    (hl : xl = listNoun pn L)
    (hf : ∀ x ∈ L, ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pn x) bc)) bp = some (Tone.zero (flag (p x))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C skim.battery (C (C xl (C bp (C bs bc))) c)) skim.battery
      = some (Tone.zero (listNoun pn (L.filter p))) := by
  subst hl
  obtain ⟨h1, h2⟩ := gateTest_spec lib pn p hf
  have h := skim_gate c bp bs bc (gateTest bp bc) (L.map pn) h1
  rw [filter_gateTest pn p _ L h2] at h
  rw [listNoun_listN, listNoun_listN]
  exact minkR_of_nock lib gul tr h

/-- **`+skip`** with a gate whose test is `p`: the items that fail it. -/
theorem skip_l2 (lib : Lib) {α : Type} (pn : α → Noun) (p : α → Bool) {L : List α} {xl bp bs bc c : Noun}
    (hl : xl = listNoun pn L)
    (hf : ∀ x ∈ L, ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pn x) bc)) bp = some (Tone.zero (flag (p x))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C skip.battery (C (C xl (C bp (C bs bc))) c)) skip.battery
      = some (Tone.zero (listNoun pn (L.filter fun x => !p x))) := by
  subst hl
  obtain ⟨h1, h2⟩ := gateTest_spec lib pn p hf
  have h := skip_gate c bp bs bc (gateTest bp bc) (L.map pn) h1
  rw [filter_gateTest pn (fun x => !p x) _ L (fun x hx => by rw [h2 x hx])] at h
  rw [listNoun_listN, listNoun_listN]
  exact minkR_of_nock lib gul tr h

/-- `all` / `any` of the encodings by a test that is `p` on them. -/
theorem all_gateTest {α : Type} (pn : α → Noun) (p : α → Bool) (t : Noun → Bool) (L : List α)
    (h : ∀ x ∈ L, t (pn x) = p x) : (L.map pn).all t = L.all p ∧ (L.map pn).any t = L.any p := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨i1, i2⟩ := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.all_cons, List.any_cons, hx, i1, i2, and_self]

/-- **`+levy`** with a gate whose test is `p`: `List.all p`. -/
theorem levy_l2 (lib : Lib) {α : Type} (pn : α → Noun) (p : α → Bool) {L : List α} {xl bp bs bc c : Noun}
    (hl : xl = listNoun pn L)
    (hf : ∀ x ∈ L, ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pn x) bc)) bp = some (Tone.zero (flag (p x))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C levy.battery (C (C xl (C bp (C bs bc))) c)) levy.battery
      = some (Tone.zero (flag (L.all p))) := by
  subst hl
  obtain ⟨h1, h2⟩ := gateTest_spec lib pn p hf
  have h := levy_gate c bp bs bc (gateTest bp bc) (L.map pn) h1
  rw [(all_gateTest pn p _ L h2).1] at h
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr h

/-- **`+lien`** with a gate whose test is `p`: `List.any p`. -/
theorem lien_l2 (lib : Lib) {α : Type} (pn : α → Noun) (p : α → Bool) {L : List α} {xl bp bs bc c : Noun}
    (hl : xl = listNoun pn L)
    (hf : ∀ x ∈ L, ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pn x) bc)) bp = some (Tone.zero (flag (p x))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C lien.battery (C (C xl (C bp (C bs bc))) c)) lien.battery
      = some (Tone.zero (flag (L.any p))) := by
  subst hl
  obtain ⟨h1, h2⟩ := gateTest_spec lib pn p hf
  have h := lien_gate c bp bs bc (gateTest bp bc) (L.map pn) h1
  rw [(all_gateTest pn p _ L h2).2] at h
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr h


/-! ## `+sort` -/

/-- The quicksort of `+sort` on a list of the model: `p c x` puts `c` before the pivot `x` (the typed twin of
`Hoon.qsort`). -/
def qsortT {α : Type} (p : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => qsortT p (xs.filter (fun c => p c x)) ++ x :: qsortT p (xs.filter (fun c => !p c x))
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    apply Nat.lt_succ_of_le
    rw [List.length_unattach]
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_attach]; exact Nat.le_refl _)

/-- The quicksort of the encodings by an order that is `p` on them is the encoding of the typed quicksort. -/
theorem qsort_map {α : Type} (pn : α → Noun) (p : α → α → Bool) (P : Noun → Noun → Bool) :
    ∀ (n : Nat) (L : List α), L.length ≤ n → (∀ x ∈ L, ∀ y ∈ L, P (pn x) (pn y) = p x y) →
      qsort P (L.map pn) = (qsortT p L).map pn := by
  intro n
  induction n with
  | zero =>
    intro L hn _
    have : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    subst this
    simp [qsort, qsortT]
  | succ n ih =>
    intro L hn h
    cases L with
    | nil => simp [qsort, qsortT]
    | cons x xs =>
      have hl : xs.length ≤ n := by simpa using hn
      have e1 : (xs.map pn).filter (fun c => P c (pn x)) = (xs.filter fun c => p c x).map pn :=
        filter_gateTest pn (fun c => p c x) _ xs (fun y hy => h y (by simp [hy]) x (by simp))
      have e2 : (xs.map pn).filter (fun c => !P c (pn x)) = (xs.filter fun c => !p c x).map pn :=
        filter_gateTest pn (fun c => !p c x) _ xs (fun y hy => by rw [h y (by simp [hy]) x (by simp)])
      have ha := ih (xs.filter fun c => p c x) (Nat.le_trans (List.length_filter_le _ _) hl)
        (fun a ha b hb => h a (List.mem_cons_of_mem _ (List.mem_filter.1 ha).1) b
          (List.mem_cons_of_mem _ (List.mem_filter.1 hb).1))
      have hb := ih (xs.filter fun c => !p c x) (Nat.le_trans (List.length_filter_le _ _) hl)
        (fun a ha b hb => h a (List.mem_cons_of_mem _ (List.mem_filter.1 ha).1) b
          (List.mem_cons_of_mem _ (List.mem_filter.1 hb).1))
      rw [List.map_cons, qsort, qsortT, e1, e2, ha, hb, List.map_append, List.map_cons]

/-- The comparison of a gate `[bp _ bc]` on two nouns, read off its Nock. -/
def gateCmp (bp bc x y : Noun) : Bool := nock (C bp (C (C x y) bc)) bp == some (A 0)

/-- **`+sort`** with a gate whose comparison is `p` (`p x y`: `x` goes before `y`), asked at the members of the
list: the quicksort `qsortT p`.  The call form of `roll_l2`. -/
theorem sort_l2 (lib : Lib) {α : Type} (pn : α → Noun) (p : α → α → Bool) {L : List α} {xl bp bs bc : Noun}
    (hl : xl = listNoun pn L)
    (hf : ∀ x ∈ L, ∀ y ∈ L, ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (pn x) (pn y)) bc)) bp = some (Tone.zero (flag (p x y))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C sort.battery (C (C xl (C bp (C bs bc))) layer2)) sort.battery
      = some (Tone.zero (listNoun pn (qsortT p L))) := by
  subst hl
  have key : ∀ x ∈ L, ∀ y ∈ L, nock (C bp (C (C (pn x) (pn y)) bc)) bp = some (loob (p x y)) ∧
      gateCmp bp bc (pn x) (pn y) = p x y := by
    intro x hx y hy
    have hn := nock_of_minkR (hf x hx y hy (A 0) [])
    refine ⟨hn, ?_⟩
    unfold gateCmp
    rw [hn]
    cases p x y <;> simp [flag]
  have h := sort_gate layer2 ⟨skid.arm_at, weld.arm_at⟩ bp bs bc (gateCmp bp bc) (L.map pn) (by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    rw [(key x hx y hy).2]
    exact (key x hx y hy).1)
  rw [qsort_map pn p _ L.length L (Nat.le_refl _) (fun x hx y hy => (key x hx y hy).2)] at h
  rw [listNoun_listN, listNoun_listN]
  exact minkR_of_nock lib gul tr h

/-- The members of the quicksort are those of the list. -/
theorem mem_qsortT {α : Type} (p : α → α → Bool) :
    ∀ (n : Nat) (L : List α), L.length ≤ n → ∀ y, y ∈ qsortT p L ↔ y ∈ L := by
  intro n
  induction n with
  | zero =>
    intro L hn y
    have : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    subst this
    simp [qsortT]
  | succ n ih =>
    intro L hn y
    cases L with
    | nil => simp [qsortT]
    | cons x xs =>
      have hl : xs.length ≤ n := by simpa using hn
      rw [qsortT, List.mem_append, List.mem_cons,
        ih _ (Nat.le_trans (List.length_filter_le _ _) hl), ih _ (Nat.le_trans (List.length_filter_le _ _) hl),
        List.mem_filter, List.mem_filter, List.mem_cons]
      cases hp : p y x <;> simp [hp] <;> exact Or.comm

#print axioms flop_l2
#print axioms zing_l2
#print axioms lent_l2
#print axioms snoc_l2
#print axioms rear_l2
#print axioms snip_l2
#print axioms scag_l2
#print axioms slag_l2
#print axioms skim_l2
#print axioms skip_l2
#print axioms levy_l2
#print axioms lien_l2
#print axioms sort_l2

end Link
end Formalization
