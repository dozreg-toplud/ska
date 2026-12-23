import lemmas.Link.Lib.MapOps
import lemmas.Hoon.DifBy
import lemmas.Link.State.JugLaws

/-!
# `+int:by` and `+dif:by` on the maps of the driver (helper k19)

`+dif-ju` (Hoon 1080) calls `(~(dif by a) b)` and `(~(int by b) a)`.  The library had no link of `+int:by` in the
live tree.  The first two parts are the proof of track P (`lemmas/Compiler/OptLinkAlJInfo.lean`, the relation `JIR`
and `jiP_of_maps`; `lemmas/Compiler/PokeLinkDifJu.lean`, `int_by_loop`, `int_by_gate`, `intBy_spec`), TAKEN OVER AS IT
STANDS: importing the first of the two files would bring 195 modules of the old tree into the link.  Then:

* `intN b a`: the entries of `a` at the keys that `b` has; `intByT_l2`: `~(int by b) a` is its noun;
* `difByT_l2`: `~(dif by a) b` is `Treap.dif a b`.
-/

namespace Formalization
namespace Link
namespace IntByL

open Nock Pill Hoon SkaModel Compiler

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The loop of `join-info`, one constructor per branch. -/
inductive JIR (jr : Noun → Noun → Noun → Prop) : Noun → Noun → Noun → Prop where
  | nilB (a : Noun) : JIR jr a (A 0) (A 0)
  | nilA (b : Noun) : b ≠ A 0 → JIR jr (A 0) b (A 0)
  | eq {a : Noun} : a ≠ A 0 → JIR jr a a a
  | same {k va la ra vb lb rb v l r : Noun} : C (C k va) (C la ra) ≠ C (C k vb) (C lb rb) →
      jr va vb v → JIR jr la lb l → JIR jr ra rb r →
      JIR jr (C (C k va) (C la ra)) (C (C k vb) (C lb rb)) (C (C k v) (C l r))
  | mg {ka va la ra kb vb lb rb x y u : Noun} : C (C ka va) (C la ra) ≠ C (C kb vb) (C lb rb) →
      kb ≠ ka → morF mugF ka kb = true → gorF mugF kb ka = true →
      JIR jr la (C (C kb vb) (C lb (A 0))) x → JIR jr (C (C ka va) (C la ra)) rb y → UniByR mugF x y u →
      JIR jr (C (C ka va) (C la ra)) (C (C kb vb) (C lb rb)) u
  | mn {ka va la ra kb vb lb rb x y u : Noun} : C (C ka va) (C la ra) ≠ C (C kb vb) (C lb rb) →
      kb ≠ ka → morF mugF ka kb = true → gorF mugF kb ka = false →
      JIR jr ra (C (C kb vb) (C (A 0) rb)) x → JIR jr (C (C ka va) (C la ra)) lb y → UniByR mugF x y u →
      JIR jr (C (C ka va) (C la ra)) (C (C kb vb) (C lb rb)) u
  | ng {ka va la ra kb vb lb rb x y u : Noun} : C (C ka va) (C la ra) ≠ C (C kb vb) (C lb rb) →
      morF mugF ka kb = false → gorF mugF ka kb = true →
      JIR jr (C (C ka va) (C la (A 0))) lb x → JIR jr ra (C (C kb vb) (C lb rb)) y → UniByR mugF x y u →
      JIR jr (C (C ka va) (C la ra)) (C (C kb vb) (C lb rb)) u
  | nn {ka va la ra kb vb lb rb x y u : Noun} : C (C ka va) (C la ra) ≠ C (C kb vb) (C lb rb) →
      morF mugF ka kb = false → gorF mugF ka kb = false →
      JIR jr (C (C ka va) (C (A 0) ra)) rb x → JIR jr la (C (C kb vb) (C lb rb)) y → UniByR mugF x y u →
      JIR jr (C (C ka va) (C la ra)) (C (C kb vb) (C lb rb)) u

/-! ## On maps -/

/-- The value at a key of both: `join-reg` of the two, or the value itself
where the two are equal (an equal subtree). -/
def JV (jr : Noun → Noun → Noun → Prop) (va vb v : Noun) : Prop := v = va ∧ va = vb ∨ jr va vb v

/-- What the loop gives on `a` and `b`: a derivation to a map with the keys
of both, the value at each `JV` of the two. -/
def JIP (jr : Noun → Noun → Noun → Prop) (a b : Noun) : Prop :=
  ∃ out, JIR jr a b out ∧ IsMap mugF out ∧
    (∀ k v, Get out k v → ∃ va vb, Get a k va ∧ Get b k vb ∧ JV jr va vb v) ∧
    ∀ k, KIn out k ↔ KIn a k ∧ KIn b k

/-- `join-reg` returns on the values of each key of both maps. -/
def JrOn (jr : Noun → Noun → Noun → Prop) (a b : Noun) : Prop :=
  ∀ k va vb, Get a k va → Get b k vb → ∃ v, jr va vb v

theorem jrOn_sub {jr : Noun → Noun → Noun → Prop} {a b a' b' : Noun} (h : JrOn jr a b)
    (ha : ∀ k v, Get a' k v → Get a k v) (hb : ∀ k v, Get b' k v → Get b k v) : JrOn jr a' b' :=
  fun k va vb h1 h2 => h k va vb (ha k va h1) (hb k vb h2)

/-- The union of the two inner products of a branch. -/
theorem ji_comb {jr : Noun → Noun → Noun → Prop} {a b a1 b1 a2 b2 x y : Noun}
    (hx : IsMap mugF x) (hy : IsMap mugF y)
    (sx : ∀ k v, Get x k v → ∃ va vb, Get a1 k va ∧ Get b1 k vb ∧ JV jr va vb v)
    (sy : ∀ k v, Get y k v → ∃ va vb, Get a2 k va ∧ Get b2 k vb ∧ JV jr va vb v)
    (s1a : ∀ k v, Get a1 k v → Get a k v) (s1b : ∀ k v, Get b1 k v → Get b k v)
    (s2a : ∀ k v, Get a2 k v → Get a k v) (s2b : ∀ k v, Get b2 k v → Get b k v)
    (kx : ∀ k, KIn x k ↔ KIn a1 k ∧ KIn b1 k) (ky : ∀ k, KIn y k ↔ KIn a2 k ∧ KIn b2 k)
    (hk : ∀ k, (KIn a1 k ∧ KIn b1 k) ∨ (KIn a2 k ∧ KIn b2 k) ↔ KIn a k ∧ KIn b k) :
    ∃ u, UniByR mugF x y u ∧ IsMap mugF u ∧
      (∀ k v, Get u k v → ∃ va vb, Get a k va ∧ Get b k vb ∧ JV jr va vb v) ∧
      ∀ k, KIn u k ↔ KIn a k ∧ KIn b k := by
  obtain ⟨u, hu, hs, hsp, _⟩ := uniByP_of_maps _ x y (Nat.le_refl _) hx hy
  refine ⟨u, hu, hs, fun k v h => ?_, fun k => ?_⟩
  · rcases (hsp k v).1 h with h | ⟨h, -⟩
    · obtain ⟨va, vb, h1, h2, h3⟩ := sy k v h
      exact ⟨va, vb, s2a _ _ h1, s2b _ _ h2, h3⟩
    · obtain ⟨va, vb, h1, h2, h3⟩ := sx k v h
      exact ⟨va, vb, s1a _ _ h1, s1b _ _ h2, h3⟩
  · rw [uniSpec_kin hsp, kx, ky, hk]

theorem get_left {k v l r k' v' : Noun} (h : Get l k' v') : Get (C (C k v) (C l r)) k' v' :=
  Get_node.2 (Or.inr (Or.inl h))

theorem get_right {k v l r k' v' : Noun} (h : Get r k' v') : Get (C (C k v) (C l r)) k' v' :=
  Get_node.2 (Or.inr (Or.inr h))

theorem get_cutR {k v l r k' v' : Noun} (h : Get (C (C k v) (C l (A 0))) k' v') :
    Get (C (C k v) (C l r)) k' v' := by
  rcases Get_node.1 h with h | h | h
  · exact Get_node.2 (Or.inl h)
  · exact get_left h
  · exact absurd h Get_atom

theorem get_cutL {k v l r k' v' : Noun} (h : Get (C (C k v) (C (A 0) r)) k' v') :
    Get (C (C k v) (C l r)) k' v' := by
  rcases Get_node.1 h with h | h | h
  · exact Get_node.2 (Or.inl h)
  · exact absurd h Get_atom
  · exact get_right h

theorem isMap_cutR {k v l r : Noun} (h : IsMap mugF (C (C k v) (C l r))) : IsMap mugF (C (C k v) (C l (A 0))) := by
  obtain ⟨hl, -, hL, -⟩ := IsMap_node h
  exact IsMap.node hl IsMap.nil hL (fun _ _ h => absurd h Get_atom)

theorem isMap_cutL {k v l r : Noun} (h : IsMap mugF (C (C k v) (C l r))) : IsMap mugF (C (C k v) (C (A 0) r)) := by
  obtain ⟨-, hr, -, hR⟩ := IsMap_node h
  exact IsMap.node IsMap.nil hr (fun _ _ h => absurd h Get_atom) hR

theorem kin_cutR {k v l k' : Noun} : KIn (C (C k v) (C l (A 0))) k' ↔ k' = k ∨ KIn l k' := by
  rw [kin_node]; simp [kin_nil]

theorem kin_cutL {k v r k' : Noun} : KIn (C (C k v) (C (A 0) r)) k' ↔ k' = k ∨ KIn r k' := by
  rw [kin_node]; simp [kin_nil]

/-- The order facts of a node, on keys. -/
theorem kin_ord {k v l r : Noun} (h : IsMap mugF (C (C k v) (C l r))) :
    (∀ k', KIn l k' → k' ≠ k ∧ gorF mugF k' k = true) ∧ (∀ k', KIn r k' → k' ≠ k ∧ gorF mugF k k' = true) := by
  obtain ⟨-, -, hL, hR⟩ := IsMap_node h
  exact ⟨fun k' ⟨w, hw⟩ => ⟨(hL k' w hw).1, (hL k' w hw).2.1⟩, fun k' ⟨w, hw⟩ => ⟨(hR k' w hw).1, (hR k' w hw).2.1⟩⟩

/-- The same key at both roots. -/
theorem jiP_same {jr : Noun → Noun → Noun → Prop} {m : Nat}
    (ih : ∀ a b, uniSz a + uniSz b < m → IsMap mugF a → IsMap mugF b → JrOn jr a b → JIP jr a b)
    {k va la ra vb lb rb : Noun} (ha : IsMap mugF (C (C k va) (C la ra))) (hb : IsMap mugF (C (C k vb) (C lb rb)))
    (hne : C (C k va) (C la ra) ≠ C (C k vb) (C lb rb))
    (hs : uniSz (C (C k va) (C la ra)) + uniSz (C (C k vb) (C lb rb)) ≤ m)
    (hj : JrOn jr (C (C k va) (C la ra)) (C (C k vb) (C lb rb))) :
    JIP jr (C (C k va) (C la ra)) (C (C k vb) (C lb rb)) := by
  obtain ⟨hla, hra, hLa, hRa⟩ := IsMap_node ha
  obtain ⟨hlb, hrb, hLb, hRb⟩ := IsMap_node hb
  obtain ⟨oLa, oRa⟩ := kin_ord ha
  obtain ⟨oLb, oRb⟩ := kin_ord hb
  rw [uni_sz_pair, uni_sz_pair] at hs
  obtain ⟨v, hv⟩ := hj k va vb (Get_node.2 (Or.inl ⟨rfl, rfl⟩)) (Get_node.2 (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨l, h1, hl, hlv, hlk⟩ := ih la lb (by omega) hla hlb
    (jrOn_sub hj (fun _ _ h => get_left h) (fun _ _ h => get_left h))
  obtain ⟨r, h2, hr, hrv, hrk⟩ := ih ra rb (by omega) hra hrb
    (jrOn_sub hj (fun _ _ h => get_right h) (fun _ _ h => get_right h))
  refine ⟨C (C k v) (C l r), JIR.same hne hv h1 h2, IsMap.node hl hr ?_ ?_, ?_, ?_⟩
  · intro k' w hw
    obtain ⟨w', -, h', -, -⟩ := hlv k' w hw
    exact hLa k' w' h'
  · intro k' w hw
    obtain ⟨w', -, h', -, -⟩ := hrv k' w hw
    exact hRa k' w' h'
  · intro k' w hw
    rcases Get_node.1 hw with ⟨rfl, rfl⟩ | hw | hw
    · exact ⟨va, vb, Get_node.2 (Or.inl ⟨rfl, rfl⟩), Get_node.2 (Or.inl ⟨rfl, rfl⟩), Or.inr hv⟩
    · obtain ⟨wa, wb, g1, g2, g3⟩ := hlv k' w hw
      exact ⟨wa, wb, get_left g1, get_left g2, g3⟩
    · obtain ⟨wa, wb, g1, g2, g3⟩ := hrv k' w hw
      exact ⟨wa, wb, get_right g1, get_right g2, g3⟩
  · intro k'
    have c1 : KIn la k' → ¬ KIn rb k' := fun h1 h2 =>
      (oLa k' h1).1 (gorF_antisymm mugF (oLa k' h1).2 (oRb k' h2).2)
    have c2 : KIn ra k' → ¬ KIn lb k' := fun h1 h2 =>
      (oLb k' h2).1 (gorF_antisymm mugF (oLb k' h2).2 (oRa k' h1).2)
    have d1 := fun h => (oLa k' h).1
    have d2 := fun h => (oRa k' h).1
    have d3 := fun h => (oLb k' h).1
    have d4 := fun h => (oRb k' h).1
    rw [kin_node, kin_node, kin_node, hlk, hrk]
    clear ih hs h1 h2 hl hr hlv hrv hlk hrk hla hra hlb hrb hLa hRa hLb hRb ha hb oLa oRa oLb oRb hj hv hne
    grind

/-- One level of the induction on the number of nodes. -/
theorem jiP_step {jr : Noun → Noun → Noun → Prop} {m : Nat}
    (ih : ∀ a b, uniSz a + uniSz b < m → IsMap mugF a → IsMap mugF b → JrOn jr a b → JIP jr a b)
    (a b : Noun) (hs : uniSz a + uniSz b ≤ m) (ha : IsMap mugF a) (hb : IsMap mugF b) (hj : JrOn jr a b) :
    JIP jr a b := by
  cases hb with
  | nil =>
    exact ⟨A 0, JIR.nilB a, IsMap.nil, fun k v h => absurd h Get_atom,
      fun k => ⟨fun h => absurd h kin_nil, fun h => absurd h.2 kin_nil⟩⟩
  | @node kb vb lb rb hlb hrb hLb hRb =>
    cases ha with
    | nil =>
      exact ⟨A 0, JIR.nilA _ (by simp), IsMap.nil, fun k v h => absurd h Get_atom,
        fun k => ⟨fun h => absurd h kin_nil, fun h => absurd h.1 kin_nil⟩⟩
    | @node ka va la ra hla hra hLa hRa =>
      have ha : IsMap mugF (C (C ka va) (C la ra)) := IsMap.node hla hra hLa hRa
      have hb : IsMap mugF (C (C kb vb) (C lb rb)) := IsMap.node hlb hrb hLb hRb
      obtain ⟨oLa, oRa⟩ := kin_ord ha
      obtain ⟨oLb, oRb⟩ := kin_ord hb
      have hs' := hs
      rw [uni_sz_pair, uni_sz_pair] at hs'
      by_cases hab : C (C ka va) (C la ra) = C (C kb vb) (C lb rb)
      · rw [hab]
        exact ⟨_, JIR.eq (by simp), hb, fun k v h => ⟨v, v, h, h, Or.inl ⟨rfl, rfl⟩⟩,
          fun k => ⟨fun h => ⟨h, h⟩, fun h => h.1⟩⟩
      by_cases mo : morF mugF ka kb = true
      · by_cases e : kb = ka
        · subst e
          exact jiP_same ih ha hb hab hs hj
        by_cases g : gorF mugF kb ka = true
        · obtain ⟨x, h1, hx, hxv, hxk⟩ := ih la (C (C kb vb) (C lb (A 0)))
            (by rw [uni_sz_pair, uni_sz_nil]; omega) hla (isMap_cutR hb)
            (jrOn_sub hj (fun _ _ h => get_left h) (fun _ _ h => get_cutR h))
          obtain ⟨y, h2, hy, hyv, hyk⟩ := ih _ rb (by rw [uni_sz_pair]; omega) ha hrb
            (jrOn_sub hj (fun _ _ h => h) (fun _ _ h => get_right h))
          obtain ⟨u, hu, ho, hov, hok⟩ := ji_comb hx hy hxv hyv (fun _ _ h => get_left h)
            (fun _ _ h => get_cutR h) (fun _ _ h => h) (fun _ _ h => get_right h) hxk hyk (fun k => by
              rw [kin_cutR, kin_node, kin_node]
              have f1 : (k = kb ∨ KIn lb k) → k ≠ ka ∧ gorF mugF k ka = true := by
                rintro (rfl | h)
                · exact ⟨e, g⟩
                · refine ⟨fun hk => ?_, gorF_trans mugF (oLb k h).2 g⟩
                  subst hk; exact e (gorF_antisymm mugF g (oLb _ h).2)
              have f2 : KIn ra k → gorF mugF ka k = true := fun h => (oRa k h).2
              have f3 : KIn ra k → k ≠ ka := fun h => (oRa k h).1
              have f4 : gorF mugF k ka = true → gorF mugF ka k = true → k = ka := fun h1 h2 =>
                gorF_antisymm mugF h1 h2
              clear h1 h2 hx hy hxv hyv hxk hyk ih hs hs' hla hra hLa hRa hlb hrb hLb hRb ha hb oLa oLb oRb hj
              grind)
          exact ⟨u, JIR.mg hab e mo g h1 h2 hu, ho, hov, hok⟩
        · have g' : gorF mugF ka kb = true := gorF_of_not mugF g
          have gf : gorF mugF kb ka = false := by simpa using g
          obtain ⟨x, h1, hx, hxv, hxk⟩ := ih ra (C (C kb vb) (C (A 0) rb))
            (by rw [uni_sz_pair, uni_sz_nil]; omega) hra (isMap_cutL hb)
            (jrOn_sub hj (fun _ _ h => get_right h) (fun _ _ h => get_cutL h))
          obtain ⟨y, h2, hy, hyv, hyk⟩ := ih _ lb (by rw [uni_sz_pair]; omega) ha hlb
            (jrOn_sub hj (fun _ _ h => h) (fun _ _ h => get_left h))
          obtain ⟨u, hu, ho, hov, hok⟩ := ji_comb hx hy hxv hyv (fun _ _ h => get_right h)
            (fun _ _ h => get_cutL h) (fun _ _ h => h) (fun _ _ h => get_left h) hxk hyk (fun k => by
              rw [kin_cutL, kin_node, kin_node]
              have f1 : (k = kb ∨ KIn rb k) → k ≠ ka ∧ gorF mugF ka k = true := by
                rintro (rfl | h)
                · exact ⟨e, g'⟩
                · refine ⟨fun hk => ?_, gorF_trans mugF g' (oRb k h).2⟩
                  subst hk; exact e (gorF_antisymm mugF (oRb _ h).2 g')
              have f2 : KIn la k → gorF mugF k ka = true := fun h => (oLa k h).2
              have f3 : KIn la k → k ≠ ka := fun h => (oLa k h).1
              have f4 : gorF mugF k ka = true → gorF mugF ka k = true → k = ka := fun h1 h2 =>
                gorF_antisymm mugF h1 h2
              clear h1 h2 hx hy hxv hyv hxk hyk ih hs hs' hla hra hLa hRa hlb hrb hLb hRb ha hb oRa oLb oRb hj
              grind)
          exact ⟨u, JIR.mn hab e mo gf h1 h2 hu, ho, hov, hok⟩
      · have mf : morF mugF ka kb = false := by simpa using mo
        have e : ka ≠ kb := fun h => by subst h; exact mo (morF_refl mugF _)
        by_cases g : gorF mugF ka kb = true
        · obtain ⟨x, h1, hx, hxv, hxk⟩ := ih (C (C ka va) (C la (A 0))) lb
            (by rw [uni_sz_pair, uni_sz_nil]; omega) (isMap_cutR ha) hlb
            (jrOn_sub hj (fun _ _ h => get_cutR h) (fun _ _ h => get_left h))
          obtain ⟨y, h2, hy, hyv, hyk⟩ := ih ra _ (by rw [uni_sz_pair]; omega) hra hb
            (jrOn_sub hj (fun _ _ h => get_right h) (fun _ _ h => h))
          obtain ⟨u, hu, ho, hov, hok⟩ := ji_comb hx hy hxv hyv (fun _ _ h => get_cutR h)
            (fun _ _ h => get_left h) (fun _ _ h => get_right h) (fun _ _ h => h) hxk hyk (fun k => by
              rw [kin_cutR, kin_node, kin_node]
              have f1 : (k = ka ∨ KIn la k) → k ≠ kb ∧ gorF mugF k kb = true := by
                rintro (rfl | h)
                · exact ⟨e, g⟩
                · refine ⟨fun hk => ?_, gorF_trans mugF (oLa k h).2 g⟩
                  subst hk; exact e (gorF_antisymm mugF g (oLa _ h).2)
              have f2 : KIn rb k → gorF mugF kb k = true := fun h => (oRb k h).2
              have f3 : KIn rb k → k ≠ kb := fun h => (oRb k h).1
              have f4 : gorF mugF k kb = true → gorF mugF kb k = true → k = kb := fun h1 h2 =>
                gorF_antisymm mugF h1 h2
              clear h1 h2 hx hy hxv hyv hxk hyk ih hs hs' hla hra hLa hRa hlb hrb hLb hRb ha hb oLa oRa oLb hj
              grind)
          exact ⟨u, JIR.ng hab mf g h1 h2 hu, ho, hov, hok⟩
        · have g' : gorF mugF kb ka = true := gorF_of_not mugF g
          have gf : gorF mugF ka kb = false := by simpa using g
          obtain ⟨x, h1, hx, hxv, hxk⟩ := ih (C (C ka va) (C (A 0) ra)) rb
            (by rw [uni_sz_pair, uni_sz_nil]; omega) (isMap_cutL ha) hrb
            (jrOn_sub hj (fun _ _ h => get_cutL h) (fun _ _ h => get_right h))
          obtain ⟨y, h2, hy, hyv, hyk⟩ := ih la _ (by rw [uni_sz_pair]; omega) hla hb
            (jrOn_sub hj (fun _ _ h => get_left h) (fun _ _ h => h))
          obtain ⟨u, hu, ho, hov, hok⟩ := ji_comb hx hy hxv hyv (fun _ _ h => get_cutL h)
            (fun _ _ h => get_right h) (fun _ _ h => get_left h) (fun _ _ h => h) hxk hyk (fun k => by
              rw [kin_cutL, kin_node, kin_node]
              have f1 : (k = ka ∨ KIn ra k) → k ≠ kb ∧ gorF mugF kb k = true := by
                rintro (rfl | h)
                · exact ⟨e, g'⟩
                · refine ⟨fun hk => ?_, gorF_trans mugF g' (oRa k h).2⟩
                  subst hk; exact e (gorF_antisymm mugF (oRa _ h).2 g')
              have f2 : KIn lb k → gorF mugF k kb = true := fun h => (oLb k h).2
              have f3 : KIn lb k → k ≠ kb := fun h => (oLb k h).1
              have f4 : gorF mugF k kb = true → gorF mugF kb k = true → k = kb := fun h1 h2 =>
                gorF_antisymm mugF h1 h2
              clear h1 h2 hx hy hxv hyv hxk hyk ih hs hs' hla hra hLa hRa hlb hrb hLb hRb ha hb oLa oRa oRb hj
              grind)
          exact ⟨u, JIR.nn hab mf gf h1 h2 hu, ho, hov, hok⟩

theorem jiP_of_maps {jr : Noun → Noun → Noun → Prop} : ∀ (m : Nat) (a b : Noun), uniSz a + uniSz b ≤ m →
    IsMap mugF a → IsMap mugF b → JrOn jr a b → JIP jr a b := by
  intro m
  induction m with
  | zero => exact jiP_step (fun a b h => absurd h (Nat.not_lt_zero _))
  | succ m ih => exact jiP_step (fun a b h ha hb hj => ih a b (by omega) ha hb hj)

/-- At a key of both maps `+int:by` keeps the value of the gate's map `b`. -/
def intJr (_ vb v : Noun) : Prop := v = vb

/-- The loop of `+int:by` on a map and itself returns the map. -/
theorem int_by_self (ctx : Noun) (hc : GorIn mugF ctx ∧ MorIn mugF ctx) : ∀ {a : Noun}, IsMap mugF a →
    nock (C by.int.loop (C by.int.battery (C a (C by.battery (C a ctx))))) by.int.loop = some a := by
  have hmor := mor_gate (mug := mugF) ctx hc.2.2
  have hm := hc.2.1
  intro a ha
  induction ha with
  | nil =>
    nock_open by.int.loop
    simp [nock_exec]
  | node _ _ _ _ ihl ihr =>
    nock_open by.int.loop
    simp [nock_exec, eqCode, hm, hmor, morF_refl, ihl, ihr]

/-- **The loop of `+int:by`** on every `JIR intJr` derivation from a map. -/
theorem int_by_loop (ctx : Noun) (hc : GorIn mugF ctx ∧ MorIn mugF ctx) :
    ∀ {a b out : Noun}, JIR intJr a b out → IsMap mugF a →
      nock (C by.int.loop (C by.int.battery (C b (C by.battery (C a ctx))))) by.int.loop = some out := by
  have hgor := gor_gate (mug := mugF) ctx hc.1.2
  have hmor := mor_gate (mug := mugF) ctx hc.2.2
  have hg := hc.1.1
  have hm := hc.2.1
  intro a b out h
  induction h with
  | nilB a =>
    intro _
    nock_open by.int.loop
    simp [nock_exec]
  | nilA b hb =>
    intro _
    nock_open by.int.loop
    simp [nock_exec, eqCode, Ne.symm hb]
  | eq _ => exact int_by_self ctx hc
  | same _ hv _ _ ih1 ih2 =>
    intro hA
    obtain ⟨hla, hra, -, -⟩ := IsMap_node hA
    unfold intJr at hv
    subst hv
    nock_open by.int.loop
    simp [nock_exec, eqCode, hm, hmor, morF_refl, ih1 hla, ih2 hra]
  | mg _ e m g _ _ hu ih1 ih2 =>
    intro hA
    have hun := uni_by_gate ctx hc hu
    nock_open by.int.loop
    simp [nock_exec, eqCode, e, m, g, hg, hm, hgor, hmor, ih1 (IsMap_node hA).1, ih2 hA, by.uni.arm_at,
      uni_by_arm, hun]
  | mn _ e m g _ _ hu ih1 ih2 =>
    intro hA
    have hun := uni_by_gate ctx hc hu
    nock_open by.int.loop
    simp [nock_exec, eqCode, e, m, g, hg, hm, hgor, hmor, ih1 (IsMap_node hA).2.1, ih2 hA, by.uni.arm_at,
      uni_by_arm, hun]
  | @ng ka _ _ _ kb _ _ _ _ _ _ _ m g _ _ hu ih1 ih2 =>
    intro hA
    have e : ka ≠ kb := fun h => by subst h; simp [morF_refl] at m
    have hun := uni_by_gate ctx hc hu
    nock_open by.int.loop
    simp [nock_exec, eqCode, e, m, g, hg, hm, hgor, hmor, ih1 (isMap_cutR hA),
      ih2 (IsMap_node hA).2.1, by.uni.arm_at, uni_by_arm, hun]
  | @nn ka _ _ _ kb _ _ _ _ _ _ _ m g _ _ hu ih1 ih2 =>
    intro hA
    have e : ka ≠ kb := fun h => by subst h; simp [morF_refl] at m
    have hun := uni_by_gate ctx hc hu
    nock_open by.int.loop
    simp [nock_exec, eqCode, e, m, g, hg, hm, hgor, hmor, ih1 (isMap_cutL hA),
      ih2 (IsMap_node hA).1, by.uni.arm_at, uni_by_arm, hun]

/-- The gate `int` of the door `by` with map `a`, slammed on `b`. -/
theorem int_by_gate (ctx : Noun) (hc : GorIn mugF ctx ∧ MorIn mugF ctx) {a b out : Noun}
    (h : JIR intJr a b out) (ha : IsMap mugF a) :
    nock (C by.int.battery (C b (C by.battery (C a ctx)))) by.int.battery = some out := by
  nock_open by.int.battery
  simp only [nock_exec, int_by_loop ctx hc h ha]

/-- **`+int:by` on two maps**: a derivation to a map holding the pairs of `b` whose key `a`
holds. -/
theorem intBy_spec {a b : Noun} (ha : IsMap mugF a) (hb : IsMap mugF b) :
    ∃ out, JIR intJr a b out ∧ IsMap mugF out ∧ ∀ k v, Get out k v ↔ Get b k v ∧ KIn a k := by
  obtain ⟨out, hJ, hm, hv, hk⟩ := jiP_of_maps (jr := intJr) _ a b (Nat.le_refl _) ha hb
    (fun _ _ vb _ _ => ⟨vb, rfl⟩)
  have hv' : ∀ k v, Get out k v → Get b k v ∧ KIn a k := fun k v h => by
    obtain ⟨va, vb, h1, h2, h3⟩ := hv k v h
    have e : v = vb := by
      rcases h3 with ⟨rfl, rfl⟩ | h3
      · rfl
      · exact h3
    subst e
    exact ⟨h2, va, h1⟩
  refine ⟨out, hJ, hm, fun k v => ⟨hv' k v, fun ⟨h1, h2⟩ => ?_⟩⟩
  obtain ⟨w, hw⟩ := (hk k).2 ⟨h2, v, h1⟩
  rw [Get.unique hb h1 (hv' k w hw).1]
  exact hw


end IntByL

open Nock SkaModel Hoon Compiler Pill SkaModel.Ana

variable {κ ν μ : Type} [DecidableEq κ] [TKey κ]

/-- `(~(int by b) a)`: the entries of `a` at the keys that `b` has. -/
def intN (b : FinMap κ μ) (a : FinMap κ ν) : FinMap κ ν :=
  ⟨fun k => if (b.1 k).isSome then a.1 k else none, by
    obtain ⟨l, hl⟩ := a.2
    exact ⟨l, fun k h => hl k (fun e => h (by simp [e]))⟩⟩

theorem get_intN (b : FinMap κ μ) (a : FinMap κ ν) (k : κ) :
    Treap.get (intN b a) k = if (Treap.get b k).isSome then Treap.get a k else none := rfl

/-- **`+int:by`** on two maps of the driver. -/
theorem intByT_l2 (lib : Lib) (f : ν → Noun) (g : μ → Noun) (b : FinMap κ μ) (a : FinMap κ ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.int.battery (C (Treap.toNoun f a) (C by.battery (C (Treap.toNoun g b) layer2))))
      by.int.battery = some (Tone.zero (Treap.toNoun f (intN b a))) := by
  obtain ⟨out, hJ, hm, hs⟩ := IntByL.intBy_spec (FinMap.isMap_toNoun g b) (FinMap.isMap_toNoun f a)
  have he := IntByL.int_by_gate layer2 gorIn_morIn_layer2 hJ (FinMap.isMap_toNoun g b)
  have e : out = FinMap.toNoun f (intN b a) := by
    apply isMap_ext hm (FinMap.isMap_toNoun f _)
    intro kn vn
    rw [hs kn vn, FinMap.get_toNoun f (intN b a)]
    constructor
    · rintro ⟨h, w, hw⟩
      obtain ⟨k, v, hk, rfl, rfl⟩ := (FinMap.get_toNoun f a _ _).1 h
      obtain ⟨k', v', hk', e, -⟩ := (FinMap.get_toNoun g b _ _).1 hw
      have e := TKey.enc_inj _ _ e
      subst e
      exact ⟨k, v, by simp [intN, hk', hk], rfl, rfl⟩
    · rintro ⟨k, v, hk, rfl, rfl⟩
      cases hb : b.1 k with
      | none => simp [intN, hb] at hk
      | some w =>
        exact ⟨(FinMap.get_toNoun f a _ _).2 ⟨k, v, by simpa [intN, hb] using hk, rfl, rfl⟩,
          g w, (FinMap.get_toNoun g b _ _).2 ⟨k, w, hb, rfl, rfl⟩⟩
  subst e
  exact minkR_of_nock lib gul tr he

/-- **`+dif:by`** on two maps of the driver: `Treap.dif`. -/
theorem difByT_l2 (lib : Lib) (f : ν → Noun) (g : μ → Noun) (a : FinMap κ ν) (b : FinMap κ μ) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.dif.battery (C (Treap.toNoun g b) (C by.battery (C (Treap.toNoun f a) layer2))))
      by.dif.battery = some (Tone.zero (Treap.toNoun f (Treap.dif a b))) := by
  obtain ⟨out, he, hm, hs⟩ := difByF_spec (FinMap.isMap_toNoun g b) _ (FinMap.isMap_toNoun f a)
  have hg : ∀ k, (Treap.dif a b).1 k = if (b.1 k).isSome then none else a.1 k := fun k => Jug.get_dif a b k
  have e : out = FinMap.toNoun f (Treap.dif a b) := by
    apply isMap_ext hm (FinMap.isMap_toNoun f _)
    intro kn vn
    rw [hs kn vn, FinMap.get_toNoun f (Treap.dif a b)]
    constructor
    · rintro ⟨h, hn⟩
      obtain ⟨k, v, hk, rfl, rfl⟩ := (FinMap.get_toNoun f a _ _).1 h
      refine ⟨k, v, ?_, rfl, rfl⟩
      rw [hg]
      cases hb : b.1 k with
      | none => simpa using hk
      | some w => exact absurd ((FinMap.get_toNoun g b _ _).2 ⟨k, w, hb, rfl, rfl⟩) (hn _)
    · rintro ⟨k, v, hk, rfl, rfl⟩
      rw [hg] at hk
      cases hb : b.1 k with
      | some w => simp [hb] at hk
      | none =>
        refine ⟨(FinMap.get_toNoun f a _ _).2 ⟨k, v, by simpa [hb] using hk, rfl, rfl⟩, fun w hw => ?_⟩
        obtain ⟨k', v', hk', e, -⟩ := (FinMap.get_toNoun g b _ _).1 hw
        have e := TKey.enc_inj _ _ e
        subst e
        rw [hb] at hk'
        cases hk'
  subst e
  exact minkR_of_nock lib gul tr (dif_by_gate layer2 gorIn_morIn_layer2 _ _ _ he)

open Lean Elab Tactic Meta in
/-- A battery of the library with no line in `lemmas/Link/Lib/registry.txt` (`+int:by`, `+dif:by`) stands in a
generated file under the name of its row (`fol5 := Pill.by.dif.battery`), and a link stated on `Pill.by.dif.battery`
does not match the formula of the call.  This step puts the battery in the place of each such name in the goal: every
constant `folN` whose value is a constant `Pill.*`.  It fails where there is none. -/
elab "l2_lib_fol" : tactic => withMainContext do
  let goal ← getMainGoal
  let env ← getEnv
  let isLib (n : Name) : Bool := match n with
    | .str _ s => s.startsWith "fol" && (match env.find? n with
        | some (.defnInfo d) => match d.value with
          | .const m _ => (`Formalization.Pill).isPrefixOf m || (`Pill).isPrefixOf m
          | _ => false
        | _ => false)
    | _ => false
  let t ← instantiateMVars (← goal.getType)
  unless (t.find? fun e => e.isConst && isLib e.constName!).isSome do throwError "l2_lib_fol: no library battery under a row's name"
  let t' ← Core.transform t (pre := fun e => do
    if e.isConst && isLib e.constName! then
      return .done (← getConstInfoDefn e.constName!).value
    return .continue)
  replaceMainGoal [← goal.replaceTargetDefEq t']

end Link
end Formalization

#print axioms Formalization.Link.intByT_l2
#print axioms Formalization.Link.difByT_l2
