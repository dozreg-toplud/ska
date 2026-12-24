import lemmas.Total.RegFast
import lemmas.Hoon.UniIn
import lemmas.Hoon.TapIn

/-!
# `+uni:in` of the model returns on two sets (track TOT, run nineteen, task 1)

`setUniF` (`RegFast.lean`) is the loop of `+uni:in` with fuel, and `setUniN` runs it at the fuel `uniFuel` of the
number of nodes.  `lemmas/Hoon/UniIn.lean` has the same loop as a relation (`UniR`) and shows that it ends on two
sets (`uniP_of_sets`): while the root of `a` comes first in `+mor` order it stays the root and the loop walks down
`b`, and symmetrically; the inner calls are on fewer nodes.  That proof gives a derivation and no depth, and a
fuelled function needs the depth.  So this file carries the same induction (`uniF_same`, `uniF_domA`, `uniF_domB`,
`uniF_step`: the text of `uni_same`, `uni_domA`, `uni_domB`, `uni_step`, the derivation replaced by a run of
`setUniF` at a fuel) with the bound: with `F` enough for every pair of fewer than `m` nodes, the walk down `b`
needs `F + (nodes of b) + 1`.  Hence `uniFuel m = 1 + 2 + .. + (m + 1)` is enough for `m` nodes.

* `setUniF_mono`: more fuel, the same answer.
* `setUniF_uniR`: an answer of `setUniF` is a derivation of `UniR` (so `setUniF` is the loop the Nock of the gate
  runs, `uni_loop`).
* **`setUniN_spec`**: on two sets `setUniN` returns a set whose members are those of both.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.Hoon

/-! ## The fuelled loop -/

theorem setUniF_mg {n : Nat} {na la ra nb lb rb x out : Noun} (e : nb ≠ na) (m : morF mugF na nb = true)
    (g : gorF mugF nb na = true) (h1 : setUniF n la (C nb (C lb (A 0))) = some x)
    (h2 : setUniF n (C na (C x ra)) rb = some out) :
    setUniF (n + 1) (C na (C la ra)) (C nb (C lb rb)) = some out := by
  simp [setUniF, e, m, g, h1, h2]

theorem setUniF_mn {n : Nat} {na la ra nb lb rb x out : Noun} (e : nb ≠ na) (m : morF mugF na nb = true)
    (g : gorF mugF nb na = false) (h1 : setUniF n ra (C nb (C (A 0) rb)) = some x)
    (h2 : setUniF n (C na (C la x)) lb = some out) :
    setUniF (n + 1) (C na (C la ra)) (C nb (C lb rb)) = some out := by
  simp [setUniF, e, m, g, h1, h2]

theorem setUniF_ng {n : Nat} {na la ra nb lb rb x out : Noun} (e : nb ≠ na) (m : morF mugF na nb = false)
    (g : gorF mugF na nb = true) (h1 : setUniF n (C na (C la (A 0))) lb = some x)
    (h2 : setUniF n ra (C nb (C x rb)) = some out) :
    setUniF (n + 1) (C na (C la ra)) (C nb (C lb rb)) = some out := by
  simp [setUniF, e, m, g, h1, h2]

theorem setUniF_nn {n : Nat} {na la ra nb lb rb x out : Noun} (e : nb ≠ na) (m : morF mugF na nb = false)
    (g : gorF mugF na nb = false) (h1 : setUniF n (C na (C (A 0) ra)) rb = some x)
    (h2 : setUniF n la (C nb (C lb x)) = some out) :
    setUniF (n + 1) (C na (C la ra)) (C nb (C lb rb)) = some out := by
  simp [setUniF, e, m, g, h1, h2]

theorem setUniF_mono' : ∀ (n : Nat) (a b : Noun) (n' : Nat) (o : Noun), n ≤ n' → setUniF n a b = some o →
    setUniF n' a b = some o := by
  intro n a b
  fun_induction setUniF n a b with
  | case1 => intro n' o _ h; simp at h
  | case2 n a =>
    intro n' o hn h
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    simpa [setUniF] using h
  | case3 n b hb =>
    intro n' o hn h
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    cases b with
    | atom v =>
      cases v with
      | zero => exact absurd rfl hb
      | succ v => simpa [setUniF] using h
    | cell x y => simpa [setUniF] using h
  | case4 n la ra nb lb rb ih2 ih1 =>
    intro n' o hn h
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, r, hr, e⟩ := h
    simp [setUniF, ih2 k l (by omega) hl, ih1 k r (by omega) hr, e]
  | case5 n na la ra nb lb rb e m g ih2 ih1 =>
    intro n' o hn h
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, ho⟩ := h
    exact setUniF_mg e m g (ih2 k x (by omega) hx) (ih1 x k o (by omega) ho)
  | case6 n na la ra nb lb rb e m g ih2 ih1 =>
    intro n' o hn h
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, ho⟩ := h
    exact setUniF_mn e m (by simpa using g) (ih2 k x (by omega) hx) (ih1 x k o (by omega) ho)
  | case7 n na la ra nb lb rb e m g ih2 ih1 =>
    intro n' o hn h
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, ho⟩ := h
    exact setUniF_ng e (by simpa using m) g (ih2 k x (by omega) hx) (ih1 x k o (by omega) ho)
  | case8 n na la ra nb lb rb e m g ih2 ih1 =>
    intro n' o hn h
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, ho⟩ := h
    exact setUniF_nn e (by simpa using m) (by simpa using g) (ih2 k x (by omega) hx) (ih1 x k o (by omega) ho)
  | case9 => intro n' o _ h; simp at h

/-- More fuel, the same answer. -/
theorem setUniF_mono {n n' : Nat} {a b o : Noun} (hn : n ≤ n') (h : setUniF n a b = some o) :
    setUniF n' a b = some o := setUniF_mono' n a b n' o hn h

/-! ## On sets, with the fuel -/

/-- What the loop gives on `a` and `b` at the fuel `f`: a set with the members of both, with at most as many nodes
as both. -/
def UniPF (f : Nat) (a b : Noun) : Prop :=
  ∃ out, setUniF f a b = some out ∧ IsSet mugF out ∧ (∀ k, Has out k ↔ Has a k ∨ Has b k) ∧
    uniSz out ≤ uniSz a + uniSz b

theorem UniPF.mono {f f' : Nat} {a b : Noun} (h : UniPF f a b) (hf : f ≤ f') : UniPF f' a b := by
  obtain ⟨out, h1, h2⟩ := h
  exact ⟨out, setUniF_mono hf h1, h2⟩

/-- The same root: both halves are unions of fewer nodes. -/
theorem uniF_same {F m : Nat}
    (ih : ∀ a b, uniSz a + uniSz b < m → IsSet mugF a → IsSet mugF b → UniPF F a b)
    {n la ra lb rb : Noun} (ha : IsSet mugF (C n (C la ra))) (hb : IsSet mugF (C n (C lb rb)))
    (hs : uniSz (C n (C la ra)) + uniSz (C n (C lb rb)) ≤ m) :
    UniPF (F + 1) (C n (C la ra)) (C n (C lb rb)) := by
  obtain ⟨hla, hra, hLa, hRa⟩ := isSet_node_iff.1 ha
  obtain ⟨hlb, hrb, hLb, hRb⟩ := isSet_node_iff.1 hb
  rw [uni_sz_node, uni_sz_node] at hs
  obtain ⟨l, h1, hl, hlk, hls⟩ := ih la lb (by omega) hla hlb
  obtain ⟨r, h2, hr, hrk, hrs⟩ := ih ra rb (by omega) hra hrb
  refine ⟨C n (C l r), by simp [setUniF, h1, h2], isSet_node_iff.2 ⟨hl, hr, fun k hk => ?_, fun k hk => ?_⟩,
    fun k => ?_, ?_⟩
  · rcases (hlk k).1 hk with h | h
    · exact hLa k h
    · exact hLb k h
  · rcases (hrk k).1 hk with h | h
    · exact hRa k h
    · exact hRb k h
  · rw [uni_has3, uni_has3, uni_has3, hlk, hrk]
    constructor
    · rintro (h | (h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro ((h | h | h) | (h | h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rw [uni_sz_node, uni_sz_node, uni_sz_node]; omega

/-- The root of `a` comes first in `+mor` order among the keys of `b`: the
loop walks down `b` with `n.a` at the root. -/
theorem uniF_domA {F m : Nat}
    (ih : ∀ a b, uniSz a + uniSz b < m → IsSet mugF a → IsSet mugF b → UniPF F a b) :
    ∀ {b : Noun}, Tree b → IsSet mugF b → ∀ na la ra, IsSet mugF (C na (C la ra)) →
      (∀ k, Has b k → morF mugF na k = true) → uniSz (C na (C la ra)) + uniSz b ≤ m →
      UniPF (F + uniSz b + 1) (C na (C la ra)) b := by
  intro b tb
  induction tb with
  | nil =>
    intro _ na la ra ha _ _
    refine ⟨_, by simp [setUniF], ha, fun k => ?_, by rw [uni_sz_nil]; omega⟩
    rw [uni_has_nil, or_false]
  | @node nb lb rb _ _ ihl ihr =>
    intro hb na la ra ha hdom hsz
    by_cases e : nb = na
    · subst e; exact (uniF_same ih ha hb hsz).mono (by omega)
    have hmo : morF mugF na nb = true := hdom nb (uni_has3.2 (Or.inl rfl))
    obtain ⟨hlb, hrb, hLb, hRb⟩ := isSet_node_iff.1 hb
    obtain ⟨hla, hra, hLa, hRa⟩ := isSet_node_iff.1 ha
    have hsz' := hsz
    rw [uni_sz_node, uni_sz_node] at hsz'
    by_cases g : gorF mugF nb na = true
    · have hsb : IsSet mugF (C nb (C lb (A 0))) :=
        isSet_node_iff.2 ⟨hlb, isSet_nil, hLb, fun k hk => absurd hk not_has_atom⟩
      obtain ⟨x, h1, hx, hxk, hxs⟩ := ih la (C nb (C lb (A 0)))
        (by rw [uni_sz_node, uni_sz_nil]; omega) hla hsb
      rw [uni_sz_node, uni_sz_nil] at hxs
      have hX : ∀ k, Has x k → k ≠ na ∧ gorF mugF k na = true ∧ morF mugF na k = true := by
        intro k hk
        rcases (hxk k).1 hk with h | h
        · exact hLa k h
        · rcases uni_has3.1 h with h | h | h
          · subst h; exact ⟨e, g, hmo⟩
          · have gk := gorF_trans mugF (hLb k h).2.1 g
            refine ⟨fun hk' => ?_, gk, hdom k (uni_has3.2 (Or.inr (Or.inl h)))⟩
            subst hk'
            exact e (gorF_antisymm mugF g (hLb k h).2.1)
          · exact absurd h not_has_atom
      have hsa : IsSet mugF (C na (C x ra)) := isSet_node_iff.2 ⟨hx, hra, hX, hRa⟩
      obtain ⟨out, h2, ho, hok, hos⟩ := ihr hrb na x ra hsa
        (fun k hk => hdom k (uni_has3.2 (Or.inr (Or.inr hk)))) (by rw [uni_sz_node]; omega)
      rw [uni_sz_node] at hos
      refine ⟨out, setUniF_mg e hmo g (setUniF_mono (by omega) h1) (setUniF_mono (by rw [uni_sz_node]; omega) h2), ho, fun k => ?_, by rw [uni_sz_node, uni_sz_node]; omega⟩
      rw [hok, uni_has3, hxk, uni_has3, uni_has3, uni_has3, uni_has_nil]
      constructor
      · rintro ((h | (h | h | h | h) | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact h.elim
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro ((h | h | h) | (h | h | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl h))))
        · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr h
    · have g' : gorF mugF na nb = true := gorF_of_not mugF g
      have gf : gorF mugF nb na = false := by simpa using g
      have hsb : IsSet mugF (C nb (C (A 0) rb)) :=
        isSet_node_iff.2 ⟨isSet_nil, hrb, fun k hk => absurd hk not_has_atom, hRb⟩
      obtain ⟨x, h1, hx, hxk, hxs⟩ := ih ra (C nb (C (A 0) rb))
        (by rw [uni_sz_node, uni_sz_nil]; omega) hra hsb
      rw [uni_sz_node, uni_sz_nil] at hxs
      have hX : ∀ k, Has x k → k ≠ na ∧ gorF mugF na k = true ∧ morF mugF na k = true := by
        intro k hk
        rcases (hxk k).1 hk with h | h
        · exact hRa k h
        · rcases uni_has3.1 h with h | h | h
          · subst h; exact ⟨e, g', hmo⟩
          · exact absurd h not_has_atom
          · have gk := gorF_trans mugF g' (hRb k h).2.1
            refine ⟨fun hk' => ?_, gk, hdom k (uni_has3.2 (Or.inr (Or.inr h)))⟩
            subst hk'
            exact e (gorF_antisymm mugF (hRb k h).2.1 g')
      have hsa : IsSet mugF (C na (C la x)) := isSet_node_iff.2 ⟨hla, hx, hLa, hX⟩
      obtain ⟨out, h2, ho, hok, hos⟩ := ihl hlb na la x hsa
        (fun k hk => hdom k (uni_has3.2 (Or.inr (Or.inl hk)))) (by rw [uni_sz_node]; omega)
      rw [uni_sz_node] at hos
      refine ⟨out, setUniF_mn e hmo gf (setUniF_mono (by omega) h1) (setUniF_mono (by rw [uni_sz_node]; omega) h2), ho, fun k => ?_, by rw [uni_sz_node, uni_sz_node]; omega⟩
      rw [hok, uni_has3, hxk, uni_has3, uni_has3, uni_has3, uni_has_nil]
      constructor
      · rintro ((h | h | h | h | h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact h.elim
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
      · rintro ((h | h | h) | (h | h | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr h
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- The root of `b` comes first in `+mor` order among the keys of `a`: the
loop walks down `a` with `n.b` at the root. -/
theorem uniF_domB {F m : Nat}
    (ih : ∀ a b, uniSz a + uniSz b < m → IsSet mugF a → IsSet mugF b → UniPF F a b) :
    ∀ {a : Noun}, Tree a → IsSet mugF a → ∀ nb lb rb, IsSet mugF (C nb (C lb rb)) →
      (∀ k, Has a k → morF mugF nb k = true) → uniSz a + uniSz (C nb (C lb rb)) ≤ m →
      UniPF (F + uniSz a + 1) a (C nb (C lb rb)) := by
  intro a ta
  induction ta with
  | nil =>
    intro _ nb lb rb hb _ _
    refine ⟨_, by simp [setUniF], hb, fun k => ?_, by rw [uni_sz_nil]; omega⟩
    rw [uni_has_nil, false_or]
  | @node na la ra _ _ ihl ihr =>
    intro ha nb lb rb hb hdom hsz
    by_cases e : nb = na
    · subst e; exact (uniF_same ih ha hb hsz).mono (by omega)
    have e' : na ≠ nb := fun h => e h.symm
    have hmo : morF mugF nb na = true := hdom na (uni_has3.2 (Or.inl rfl))
    have hmf : morF mugF na nb = false := by
      cases h : morF mugF na nb
      · rfl
      · exact absurd (morF_antisymm mugF hmo h) e
    obtain ⟨hlb, hrb, hLb, hRb⟩ := isSet_node_iff.1 hb
    obtain ⟨hla, hra, hLa, hRa⟩ := isSet_node_iff.1 ha
    have hsz' := hsz
    rw [uni_sz_node, uni_sz_node] at hsz'
    by_cases g : gorF mugF na nb = true
    · have hsa : IsSet mugF (C na (C la (A 0))) :=
        isSet_node_iff.2 ⟨hla, isSet_nil, hLa, fun k hk => absurd hk not_has_atom⟩
      obtain ⟨x, h1, hx, hxk, hxs⟩ := ih (C na (C la (A 0))) lb
        (by rw [uni_sz_node, uni_sz_nil]; omega) hsa hlb
      rw [uni_sz_node, uni_sz_nil] at hxs
      have hX : ∀ k, Has x k → k ≠ nb ∧ gorF mugF k nb = true ∧ morF mugF nb k = true := by
        intro k hk
        rcases (hxk k).1 hk with h | h
        · rcases uni_has3.1 h with h | h | h
          · subst h; exact ⟨e', g, hmo⟩
          · have gk := gorF_trans mugF (hLa k h).2.1 g
            refine ⟨fun hk' => ?_, gk, hdom k (uni_has3.2 (Or.inr (Or.inl h)))⟩
            subst hk'
            exact e (gorF_antisymm mugF (hLa k h).2.1 g)
          · exact absurd h not_has_atom
        · exact hLb k h
      have hsb : IsSet mugF (C nb (C x rb)) := isSet_node_iff.2 ⟨hx, hrb, hX, hRb⟩
      obtain ⟨out, h2, ho, hok, hos⟩ := ihr hra nb x rb hsb
        (fun k hk => hdom k (uni_has3.2 (Or.inr (Or.inr hk)))) (by rw [uni_sz_node]; omega)
      rw [uni_sz_node] at hos
      refine ⟨out, setUniF_ng e hmf g (setUniF_mono (by omega) h1) (setUniF_mono (by rw [uni_sz_node]; omega) h2), ho, fun k => ?_, by rw [uni_sz_node, uni_sz_node]; omega⟩
      simp only [hok, hxk, uni_has3, uni_has_nil, or_false, false_or, or_assoc, or_comm, or_left_comm]
    · have g' : gorF mugF nb na = true := gorF_of_not mugF g
      have gf : gorF mugF na nb = false := by simpa using g
      have hsa : IsSet mugF (C na (C (A 0) ra)) :=
        isSet_node_iff.2 ⟨isSet_nil, hra, fun k hk => absurd hk not_has_atom, hRa⟩
      obtain ⟨x, h1, hx, hxk, hxs⟩ := ih (C na (C (A 0) ra)) rb
        (by rw [uni_sz_node, uni_sz_nil]; omega) hsa hrb
      rw [uni_sz_node, uni_sz_nil] at hxs
      have hX : ∀ k, Has x k → k ≠ nb ∧ gorF mugF nb k = true ∧ morF mugF nb k = true := by
        intro k hk
        rcases (hxk k).1 hk with h | h
        · rcases uni_has3.1 h with h | h | h
          · subst h; exact ⟨e', g', hmo⟩
          · exact absurd h not_has_atom
          · have gk := gorF_trans mugF g' (hRa k h).2.1
            refine ⟨fun hk' => ?_, gk, hdom k (uni_has3.2 (Or.inr (Or.inr h)))⟩
            subst hk'
            exact e (gorF_antisymm mugF g' (hRa k h).2.1)
        · exact hRb k h
      have hsb : IsSet mugF (C nb (C lb x)) := isSet_node_iff.2 ⟨hlb, hx, hLb, hX⟩
      obtain ⟨out, h2, ho, hok, hos⟩ := ihl hla nb lb x hsb
        (fun k hk => hdom k (uni_has3.2 (Or.inr (Or.inl hk)))) (by rw [uni_sz_node]; omega)
      rw [uni_sz_node] at hos
      refine ⟨out, setUniF_nn e hmf gf (setUniF_mono (by omega) h1) (setUniF_mono (by rw [uni_sz_node]; omega) h2), ho, fun k => ?_, by rw [uni_sz_node, uni_sz_node]; omega⟩
      simp only [hok, hxk, uni_has3, uni_has_nil, or_false, false_or, or_assoc, or_comm, or_left_comm]

/-- One level of the induction on the number of nodes. -/
theorem uniF_step {F m : Nat}
    (ih : ∀ a b, uniSz a + uniSz b < m → IsSet mugF a → IsSet mugF b → UniPF F a b)
    (a b : Noun) (hs : uniSz a + uniSz b ≤ m) (ha : IsSet mugF a) (hb : IsSet mugF b) :
    UniPF (F + m + 1) a b := by
  have ta := Tree.of_isSet ha
  have tb := Tree.of_isSet hb
  cases tb with
  | nil => exact ⟨a, by simp [setUniF], ha, fun k => by rw [uni_has_nil, or_false], by rw [uni_sz_nil]; omega⟩
  | @node nb lb rb _ _ =>
    obtain ⟨_, _, hLb, hRb⟩ := isSet_node_iff.1 hb
    cases ta with
    | nil => exact (uniF_domB ih Tree.nil ha nb lb rb hb (fun k hk => absurd hk not_has_atom) hs).mono (by rw [uni_sz_nil]; omega)
    | @node na la ra tla tra =>
      obtain ⟨_, _, hLa, hRa⟩ := isSet_node_iff.1 ha
      by_cases mo : morF mugF na nb = true
      · refine (uniF_domA ih (Tree.node (by assumption) (by assumption)) hb na la ra ha (fun k hk => ?_) hs).mono (by omega)
        rcases uni_has3.1 hk with h | h | h
        · subst h; exact mo
        · exact morF_trans mugF mo (hLb k h).2.2
        · exact morF_trans mugF mo (hRb k h).2.2
      · have mo' := morF_of_not mugF mo
        refine (uniF_domB ih (Tree.node tla tra) ha nb lb rb hb (fun k hk => ?_) hs).mono (by omega)
        rcases uni_has3.1 hk with h | h | h
        · subst h; exact mo'
        · exact morF_trans mugF mo' (hLa k h).2.2
        · exact morF_trans mugF mo' (hRa k h).2.2

/-- **The fuel of `setUniN` is enough** for two sets of `m` nodes together. -/
theorem uniPF_of_sets : ∀ (m : Nat) (a b : Noun), uniSz a + uniSz b ≤ m →
    IsSet mugF a → IsSet mugF b → UniPF (uniFuel m) a b := by
  intro m
  induction m with
  | zero =>
    intro a b hs ha hb
    exact (uniF_step (F := 0) (fun a b h => absurd h (Nat.not_lt_zero _)) a b hs ha hb).mono (by simp [uniFuel])
  | succ m ih =>
    intro a b hs ha hb
    exact (uniF_step (fun a b h ha hb => ih a b (by omega) ha hb) a b hs ha hb).mono (by simp [uniFuel]; omega)

/-- **`+uni:in` of the model returns on two sets**: a set whose members are those of both. -/
theorem setUniN_spec {a b : Noun} (ha : IsSet mugF a) (hb : IsSet mugF b) :
    ∃ out, setUniN a b = some out ∧ IsSet mugF out ∧ ∀ k, Has out k ↔ Has a k ∨ Has b k := by
  unfold setUniN
  by_cases e : a = b
  · subst e
    exact ⟨a, by simp, ha, fun k => ⟨Or.inl, fun h => h.elim id id⟩⟩
  · obtain ⟨out, h, hs, hk, _⟩ := uniPF_of_sets _ a b (Nat.le_refl _) ha hb
    exact ⟨out, by simp [e, h], hs, hk⟩

/-- An answer of the fuelled loop is a derivation of the relation `UniR` of `lemmas/Hoon/UniIn.lean`, which
`uni_loop` there runs as the Nock of the gate. -/
theorem setUniF_uniR : ∀ (n : Nat) (a b o : Noun), setUniF n a b = some o → UniR mugF a b o := by
  intro n a b
  fun_induction setUniF n a b with
  | case1 => intro o h; simp at h
  | case2 n a => intro o h; simp only [Option.some.injEq] at h; subst h; exact UniR.nilB _
  | case3 n b hb => intro o h; simp only [Option.some.injEq] at h; subst h; exact UniR.nilA _ hb
  | case4 n la ra nb lb rb ih2 ih1 =>
    intro o h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, r, hr, e⟩ := h
    subst e
    exact UniR.same (ih2 l hl) (ih1 r hr)
  | case5 n na la ra nb lb rb e m g ih2 ih1 =>
    intro o h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, ho⟩ := h
    exact UniR.mg e m g (ih2 x hx) (ih1 x o ho)
  | case6 n na la ra nb lb rb e m g ih2 ih1 =>
    intro o h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, ho⟩ := h
    exact UniR.mn e m (by simpa using g) (ih2 x hx) (ih1 x o ho)
  | case7 n na la ra nb lb rb e m g ih2 ih1 =>
    intro o h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, ho⟩ := h
    exact UniR.ng e (by simpa using m) g (ih2 x hx) (ih1 x o ho)
  | case8 n na la ra nb lb rb e m g ih2 ih1 =>
    intro o h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, ho⟩ := h
    exact UniR.nn e (by simpa using m) (by simpa using g) (ih2 x hx) (ih1 x o ho)
  | case9 => intro o h; simp at h

end Formalization.SkaModel.Total
