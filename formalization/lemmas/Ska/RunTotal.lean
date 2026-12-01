import lemmas.Ska.RunAsserts
import lemmas.Ska.CompWholeKern
import lemmas.Ska.CompNestCoerce

/-!
# The walks of `+run` return: `+kerf`, `+mede`, `+collapse-lazy-atom` (track T, README Gaps 34)

Step 3 of `MonoRunTotal` for the arms that walk a lazy need with `+walk-lazy`, and the first half
of step 5 (`+kerf`).  Each returns from a state in `%run` mode under conditions on the NEED and on
the BLOCKS of its labels, stated here once for every `S` and `Map`:

* `Ret m g Q`: `m` returns from `g`, with a result and a state that meet `Q` (totality, pointwise
  in the state).  `Ret.bind`, `Ret.pure`, `Ret.spec` (a totality with a partial-correctness
  lemma of the library gives the strong postcondition).
* `Up g g'`: the mode stays, the counters grow, a block that is there stays, a tag that is there
  stays; a new tag is at a new label or at one with no block (`tnew`), a tagged block with no
  parameter that ends in a `%hop` stays so (`hop`), an untagged block keeps where it hops
  (`same`).  `Below g`: every block and tag is below the label counter (`Up.below`).  `Up.step`,
  `Up.body`, `Up.of_eq`: the three kinds of step.  `OnlyRe g g'`: only `re` grew.
* `lookPath_some` (no condition), `sureRequireLook_some` (no look at axis `0`).
* `kernLoop_ret`: `+kern-need` returns when the source register is not in the need and both are
  below the counter (its asserts `?< =(r d)`).
* `addOps_ret` (the block is there), `proxy_ret` (the tag is there: `~(got by tags)`).
* **`walkLazy_ret`**: the walk returns, keeping an invariant of the state, when its gate does at
  every node (`Nodes`: the block and sure need at the top, and of every entry).
* **`kerf_ret`**, `kern_ret`: `+kerf` returns when no sure need of the lazy need looks at axis
  `0`, every register of it is below the counter, and every entry's label has a block and a tag.
* **`medeL_ret`**: `+mede` returns when no sure need looks at axis `0` and every entry's label
  has a block.
* **`collapse_ret`**: `+collapse-lazy-atom` returns when the jump passes no argument, no sure need
  looks at axis `0`, the jump's block is there, and every entry's label has a block and a tag.

What they leave of `MonoRunTotal` is in README Gaps 34.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## Returning -/

/-- **`m` returns from `g`**, with a result and a state that meet `Q`. -/
def Ret {α : Type} (m : CM Map α) (g : Gen Map) (Q : α → Gen Map → Prop) : Prop :=
  ∃ x g', m g = some (x, g') ∧ Q x g'

namespace Ret

theorem pure {α : Type} {a : α} {g : Gen Map} {Q : α → Gen Map → Prop} (h : Q a g) :
    Ret (Pure.pure a : CM Map α) g Q := ⟨a, g, rfl, h⟩

theorem bind {α β : Type} {m : CM Map α} {f : α → CM Map β} {g : Gen Map} {Q : α → Gen Map → Prop}
    {R : β → Gen Map → Prop} (hm : Ret m g Q) (hf : ∀ x g', Q x g' → Ret (f x) g' R) : Ret (m >>= f) g R := by
  obtain ⟨x, g1, e1, q⟩ := hm
  obtain ⟨y, g2, e2, r⟩ := hf x g1 q
  exact ⟨y, g2, by rw [bind_apply, e1]; exact e2, r⟩

theorem mono {α : Type} {m : CM Map α} {g : Gen Map} {Q R : α → Gen Map → Prop} (h : Ret m g Q)
    (hqr : ∀ x g', Q x g' → R x g') : Ret m g R := by
  obtain ⟨x, g1, e1, q⟩ := h
  exact ⟨x, g1, e1, hqr x g1 q⟩

/-- A totality and a fact of every result give both. -/
theorem spec {α : Type} {m : CM Map α} {g : Gen Map} {Q P : α → Gen Map → Prop} (h : Ret m g Q)
    (hp : ∀ x g', m g = some (x, g') → P x g') : Ret m g fun x g' => Q x g' ∧ P x g' := by
  obtain ⟨x, g1, e1, q⟩ := h
  exact ⟨x, g1, e1, q, hp x g1 e1⟩

theorem of_some {α : Type} {m : CM Map α} {g g' : Gen Map} {x : α} {Q : α → Gen Map → Prop}
    (e : m g = some (x, g')) (h : Q x g') : Ret m g Q := ⟨x, g', e, h⟩

end Ret

theorem ret_re (g : Gen Map) : Ret (re : CM Map Nat) g fun r g' => r = g.re ∧ g' = { g with re := g.re + 1 } :=
  ⟨_, _, rfl, rfl, rfl⟩

theorem ret_get (g : Gen Map) : Ret (get : CM Map (Gen Map)) g fun x g' => x = g ∧ g' = g := ⟨_, _, rfl, rfl, rfl⟩

/-! ## The state grows -/

/-- Block `o` is there. -/
def HasB (g : Gen Map) (o : Nat) : Prop := (HoonMap.get g.blocks o).isSome = true

/-- Block `o` has a tag. -/
def HasT (g : Gen Map) (o : Nat) : Prop := (HoonMap.get g.tags o).isSome = true

/-- Block `o` has no parameter and ends in a `%hop` (what `+insert-hop` asks of a lazy block). -/
def HopB (g : Gen Map) (o : Nat) : Prop :=
  ∃ b, HoonMap.get g.blocks o = some b ∧ b.par = [] ∧ ∃ t, b.fin = Termin.hop t

/-- Block `o` ends in a `%hop` to block `t` (what `+sect`'s thread asks of the two ends of the
branches). -/
def HopTo (g : Gen Map) (o t : Nat) : Prop :=
  ∃ b, HoonMap.get g.blocks o = some b ∧ ∃ j, b.fin = Termin.hop j ∧ j.there = t

/-- Where block `o` of `g` hops, block `o` of `g'` hops. -/
def SameB (g g' : Gen Map) (o : Nat) : Prop := ∀ t, HopTo g o t → HopTo g' o t

/-- **Every block and every tag is at a label that is made** (below the label counter). -/
def Below (g : Gen Map) : Prop := ∀ o, HasB g o ∨ HasT g o → o < g.bo

/-- **The state grows**: the mode stays, the counters do not fall, a block that is there stays,
a tag that is there stays, a new tag or block is at a made label, and a new tag at a new label or
at one that had no block (`tnew`); below the old label counter, a tagged block with no parameter
that ends in a `%hop` stays so (`hop`: `+insert-hop` re-points it), and an untagged block that
hops keeps hopping to the same block (`same`). -/
structure Up (g g' : Gen Map) : Prop where
  drop : g'.drop = g.drop
  re : g.re ≤ g'.re
  bo : g.bo ≤ g'.bo
  blocks : ∀ o, HasB g o → HasB g' o
  tags : ∀ o, HasT g o → HasT g' o
  bnew : ∀ o, HasB g' o → HasB g o ∨ o < g'.bo
  tnew : ∀ o, HasT g' o → HasT g o ∨ (o < g'.bo ∧ (g.bo ≤ o ∨ ¬ HasB g o))
  hop : ∀ o, o < g.bo → HasT g o → HopB g o → HopB g' o
  same : ∀ o, o < g.bo → ¬ HasT g o → SameB g g' o

theorem Up.refl (g : Gen Map) : Up g g :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => Or.inl h, fun _ h => Or.inl h,
    fun _ _ _ h => h, fun _ _ _ _ h => h⟩

theorem HopTo.hasB {g : Gen Map} {o t : Nat} (h : HopTo g o t) : HasB g o := by
  obtain ⟨b, e, -⟩ := h
  unfold HasB; rw [e]; rfl

theorem HopB.hasB {g : Gen Map} {o : Nat} (h : HopB g o) : HasB g o := by
  obtain ⟨b, e, -⟩ := h
  unfold HasB; rw [e]; rfl

/-- An untagged block below the old label counter is untagged still. -/
theorem Up.untag {g g' : Gen Map} (u : Up g g') {o : Nat} (ho : o < g.bo) (hb : HasB g o) (h : ¬ HasT g o) :
    ¬ HasT g' o := fun h' => by
  rcases u.tnew o h' with h1 | ⟨-, h1 | h1⟩
  · exact h h1
  · omega
  · exact h1 hb

theorem Up.trans {a b c : Gen Map} (h1 : Up a b) (h2 : Up b c) : Up a c :=
  ⟨h2.drop.trans h1.drop, Nat.le_trans h1.re h2.re, Nat.le_trans h1.bo h2.bo, fun o h => h2.blocks o (h1.blocks o h),
    fun o h => h2.tags o (h1.tags o h),
    fun o h => by
      rcases h2.bnew o h with h' | h'
      · rcases h1.bnew o h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (Nat.lt_of_lt_of_le h'' h2.bo)
      · exact Or.inr h',
    fun o h => by
      rcases h2.tnew o h with h' | ⟨l', h'⟩
      · rcases h1.tnew o h' with h'' | ⟨l'', h''⟩
        · exact Or.inl h''
        · exact Or.inr ⟨Nat.lt_of_lt_of_le l'' h2.bo, h''⟩
      · refine Or.inr ⟨l', ?_⟩
        rcases h' with h' | h'
        · exact Or.inl (Nat.le_trans h1.bo h')
        · exact Or.inr fun hb => h' (h1.blocks o hb),
    fun o ho ht hh => h2.hop o (Nat.lt_of_lt_of_le ho h1.bo) (h1.tags o ht) (h1.hop o ho ht hh),
    fun o ho ht t hb =>
      h2.same o (Nat.lt_of_lt_of_le ho h1.bo) (h1.untag ho hb.hasB ht) t (h1.same o ho ht t hb)⟩

theorem Up.below {g g' : Gen Map} (u : Up g g') (h : Below g) : Below g' := fun o ho => by
  rcases ho with ho | ho
  · rcases u.bnew o ho with h1 | h1
    · exact Nat.lt_of_lt_of_le (h o (Or.inl h1)) u.bo
    · exact h1
  · rcases u.tnew o ho with h1 | h1
    · exact Nat.lt_of_lt_of_le (h o (Or.inr h1)) u.bo
    · exact h1.1

/-- **A step that changes blocks and tags only at labels from `k` on** extends any growth from a
state whose label counter is at most `k` (a new block, a tag on a new block). -/
theorem Up.step {g0 g g' : Gen Map} (u : Up g0 g) {k : Nat} (hk : g0.bo ≤ k) (hd : g'.drop = g.drop)
    (hre : g.re ≤ g'.re) (hbo : g.bo ≤ g'.bo) (hb : ∀ o, HasB g o → HasB g' o)
    (hbk : ∀ o, o < k → HoonMap.get g'.blocks o = HoonMap.get g.blocks o) (hbn : ∀ o, HasB g' o → HasB g o ∨ o < g'.bo)
    (ht : ∀ o, HasT g o → HasT g' o) (htk : ∀ o, HasT g' o → HasT g o ∨ (k ≤ o ∧ o < g'.bo)) : Up g0 g' :=
  ⟨hd.trans u.drop, Nat.le_trans u.re hre, Nat.le_trans u.bo hbo, fun o h => hb o (u.blocks o h),
    fun o h => ht o (u.tags o h),
    fun o h => by
      rcases hbn o h with h' | h'
      · rcases u.bnew o h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (Nat.lt_of_lt_of_le h'' hbo)
      · exact Or.inr h',
    fun o h => by
      rcases htk o h with h' | h'
      · rcases u.tnew o h' with h'' | ⟨l'', h''⟩
        · exact Or.inl h''
        · exact Or.inr ⟨Nat.lt_of_lt_of_le l'' hbo, h''⟩
      · exact Or.inr ⟨h'.2, Or.inl (Nat.le_trans hk h'.1)⟩,
    fun o ho ht' hh => by
      obtain ⟨b, e, p⟩ := u.hop o ho ht' hh
      exact ⟨b, by rw [hbk o (Nat.lt_of_lt_of_le ho hk)]; exact e, p⟩,
    fun o ho ht' t hb' => by
      obtain ⟨b1, e1, p1⟩ := u.same o ho ht' t hb'
      exact ⟨b1, by rw [hbk o (Nat.lt_of_lt_of_le ho hk)]; exact e1, p1⟩⟩

/-- **A step that keeps the tags and, of every block that is there, the parameters and the end**
(ops put in front of a body). -/
theorem Up.body {g g' : Gen Map} (hd : g'.drop = g.drop) (hre : g.re ≤ g'.re) (hbo : g.bo ≤ g'.bo)
    (ht : g'.tags = g.tags)
    (hs : ∀ o b, HoonMap.get g.blocks o = some b → ∃ b', HoonMap.get g'.blocks o = some b' ∧ b'.par = b.par ∧ b'.fin = b.fin)
    (hn : ∀ o, HasB g' o → HasB g o) : Up g g' :=
  ⟨hd, hre, hbo,
    fun o h => by
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨b', e', -⟩ := hs o b e
      unfold HasB; rw [e']; rfl,
    fun o h => by unfold HasT at h ⊢; rw [ht]; exact h,
    fun o h => Or.inl (hn o h),
    fun o h => Or.inl (by unfold HasT at h ⊢; rw [ht] at h; exact h),
    fun o _ _ hh => by
      obtain ⟨b, e, p, t, f⟩ := hh
      obtain ⟨b', e', p', f'⟩ := hs o b e
      exact ⟨b', e', p'.trans p, t, f'.trans f⟩,
    fun o _ _ t hh => by
      obtain ⟨b, e, j, f, hj⟩ := hh
      obtain ⟨b', e', p', f'⟩ := hs o b e
      exact ⟨b', e', j, f'.trans f, hj⟩⟩

/-- A step that keeps the blocks and the tags. -/
theorem Up.of_eq {g g' : Gen Map} (hd : g'.drop = g.drop) (hre : g.re ≤ g'.re) (hbo : g.bo ≤ g'.bo)
    (hb : g'.blocks = g.blocks) (ht : g'.tags = g.tags) : Up g g' :=
  Up.body hd hre hbo ht (fun o b h => ⟨b, by rw [hb]; exact h, rfl, rfl⟩) (fun o h => by unfold HasB at h ⊢; rw [hb] at h; exact h)

/-- **Only `re` grew.** -/
def OnlyRe (g g' : Gen Map) : Prop := ∃ k, g' = { g with re := k } ∧ g.re ≤ k

theorem OnlyRe.refl (g : Gen Map) : OnlyRe g g := ⟨g.re, rfl, Nat.le_refl _⟩

theorem OnlyRe.trans {a b c : Gen Map} (h1 : OnlyRe a b) (h2 : OnlyRe b c) : OnlyRe a c := by
  obtain ⟨k1, rfl, l1⟩ := h1
  obtain ⟨k2, rfl, l2⟩ := h2
  exact ⟨k2, rfl, Nat.le_trans l1 l2⟩

theorem OnlyRe.succ (g : Gen Map) : OnlyRe g { g with re := g.re + 1 } := ⟨_, rfl, Nat.le_succ _⟩

theorem OnlyRe.le {g g' : Gen Map} (h : OnlyRe g g') : g.re ≤ g'.re := by
  obtain ⟨k, rfl, l⟩ := h; exact l

theorem OnlyRe.up {g g' : Gen Map} (h : OnlyRe g g') : Up g g' := by
  obtain ⟨k, rfl, l⟩ := h
  exact Up.of_eq rfl l (Nat.le_refl _) rfl rfl

/-! ## `+sure-require-look` -/

/-- The loop of `+sure-require-look` for one axis returns from every state. -/
theorem lookPath_some : ∀ (axe : Nat) (ned : Need) (g : Gen Map), ∃ p, lookPath ned axe g = some p := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned g
    rw [lookPath.eq_def]
    by_cases ha : axe ≤ 1
    · simp only [ha, dite_true]
      cases ned <;> simp [re, bind, StateT.bind, Pure.pure, StateT.pure]
    · have hm := mas_lt axe (by omega)
      simp only [ha, dite_false]
      split
      · obtain ⟨p, hp⟩ := ih (mas axe) hm (split3 ned).2.1 g
        simp [bind, StateT.bind, hp, Pure.pure, StateT.pure]
      · obtain ⟨p, hp⟩ := ih (mas axe) hm (split3 ned).2.2 g
        simp [bind, StateT.bind, hp, Pure.pure, StateT.pure]

/-- No look at axis `0` (the Hoon's `?<  =(0 axe)` in `+sure-require-look`, `+split-sure`,
`+into-sure`). -/
def LokOK (s : Sure S) : Prop := ∀ y ∈ HoonSet.toList s.lok, y ≠ 0

theorem foldLook_some : ∀ (l : List Nat) (acc : CM Map Need), (∀ y ∈ l, y ≠ 0) → (∀ g, ∃ p, acc g = some p) →
    ∀ g, ∃ p, (l.foldl (fun (acc : CM Map Need) axe => do
      let ned ← acc
      if axe = 1 then Pure.pure ned else
      if axe = 0 then fun _ => Option.none else
      lookPath ned axe) acc) g = some p
  | [], acc, _, ha => ha
  | a :: l, acc, hl, ha => foldLook_some l _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (fun g => by
      obtain ⟨⟨ned, g1⟩, e⟩ := ha g
      show ∃ p, (acc >>= _) g = some p
      rw [bind_apply, e]
      show ∃ p, (if a = 1 then (Pure.pure ned : CM Map Need) else
        if a = 0 then fun _ => Option.none else lookPath ned a) g1 = some p
      by_cases h1 : a = 1
      · rw [if_pos h1]; exact ⟨_, rfl⟩
      · rw [if_neg h1, if_neg (hl a List.mem_cons_self)]; exact lookPath_some a ned g1)

/-- **`+sure-require-look` returns** where the sure need looks at no axis `0`; only `re` grows,
and the registers of its need are the sure need's or new ones. -/
theorem sureRequireLook_ret {sur : Sure S} (hl : LokOK sur) (g : Gen Map) :
    Ret (sureRequireLook sur : CM Map Need) g fun ned g' =>
      OnlyRe g g' ∧ ∀ r, NMem ned r → NMem sur.ned r ∨ (g.re ≤ r ∧ r < g'.re) := by
  obtain ⟨⟨ned, g'⟩, e⟩ : ∃ p, (sureRequireLook sur : CM Map Need) g = some p := by
    unfold sureRequireLook
    exact foldLook_some _ _ hl (fun g => ⟨_, rfl⟩) g
  have L := sureRequireLook_spec e
  obtain ⟨k, hk⟩ := L.gen
  exact ⟨ned, g', e, ⟨k, hk, by have := L.le; rw [hk] at this; exact this⟩, L.mem⟩

/-! ## `+kern-need` -/

/-- The case `%both` of `+kern-need` returns, from the totality of its two halves. -/
theorem kernBoth_ret {h t : Need} {r d : Nat} (hrd : r ≠ d)
    (ihh : ∀ (r : Nat) (ops : List Pole) (g : Gen Map), ¬ NMem h r → (∀ x, NMem h x → x < g.re) → r < g.re →
      Ret (kernLoop r h ops) g fun _ g' => OnlyRe g g')
    (iht : ∀ (r : Nat) (ops : List Pole) (g : Gen Map), ¬ NMem t r → (∀ x, NMem t x → x < g.re) → r < g.re →
      Ret (kernLoop r t ops) g fun _ g' => OnlyRe g g')
    (ops : List Pole) (g : Gen Map) (hh : ∀ x, NMem h x → x < g.re) (ht : ∀ x, NMem t x → x < g.re) :
    Ret (kernBoth r d (fun x a => kernLoop x h a) (fun x a => kernLoop x t a) ops) g fun _ g' => OnlyRe g g' := by
  unfold kernBoth
  refine Ret.bind (ret_re g) fun rt g1 e => ?_
  obtain ⟨rfl, rfl⟩ := e
  refine Ret.bind (iht g.re ops _ (fun hm => Nat.lt_irrefl _ (ht _ hm))
    (fun x hx => Nat.lt_succ_of_lt (ht x hx)) (Nat.lt_succ_self _)) fun ops1 g2 h2 => ?_
  have l2 : g.re + 1 ≤ g2.re := h2.le
  refine Ret.bind (ret_re g2) fun rh g3 e => ?_
  obtain ⟨rfl, rfl⟩ := e
  refine Ret.bind (ihh g2.re _ _ (fun hm => by have := hh _ hm; omega)
    (fun x hx => by have := hh x hx; show x < g2.re + 1; omega) (Nat.lt_succ_self _)) fun ops2 g4 h4 => ?_
  simp only [if_neg hrd]
  exact Ret.pure (((OnlyRe.succ g).trans h2).trans ((OnlyRe.succ g2).trans h4))

/-- **`+kern-need` returns** when the source register is not in the need and both are below the
counter; only `re` grows. -/
theorem kernLoop_ret : ∀ (ned : Need) (r : Nat) (ops : List Pole) (g : Gen Map), ¬ NMem ned r →
    (∀ x, NMem ned x → x < g.re) → r < g.re → Ret (kernLoop r ned ops) g fun _ g' => OnlyRe g g' := by
  intro ned
  induction ned with
  | none => intro r ops g _ _ _; unfold kernLoop; exact Ret.pure (OnlyRe.refl g)
  | this d =>
    intro r ops g hn _ _
    unfold kernLoop
    rw [if_neg (fun e => hn (by simp [NMem, e]))]
    exact Ret.pure (OnlyRe.refl g)
  | pair p q ihp ihq =>
    intro r ops g hn hb hr
    unfold kernLoop
    refine Ret.bind (ret_re g) fun rn g1 e => ?_
    obtain ⟨rfl, rfl⟩ := e
    refine (kernBoth_ret (by omega) ihp ihq ops _ (fun x hx => Nat.lt_succ_of_lt (hb x (by simp [NMem, hx])))
      (fun x hx => Nat.lt_succ_of_lt (hb x (by simp [NMem, hx])))).mono fun _ g' h => (OnlyRe.succ g).trans h
  | both d h t ihh iht =>
    intro r ops g hn hb hr
    unfold kernLoop
    exact kernBoth_ret (fun e => hn (by simp [NMem, e])) ihh iht ops g (fun x hx => hb x (by simp [NMem, hx]))
      (fun x hx => hb x (by simp [NMem, hx]))

/-! ## `+add-ops`, `+proxy`, `+emit` -/

/-- **`+add-ops` returns** where the block is there. -/
theorem addOps_ret {g : Gen Map} {o : Nat} (hb : HasB g o) (ops : List Pole) :
    Ret (addOps o ops : CM Map Unit) g fun _ g' => Up g g' ∧ g'.re = g.re := by
  by_cases hd : g.drop = true
  · exact ⟨(), g, by simp [addOps, hd], Up.refl g, rfl⟩
  · obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp hb
    refine ⟨(), { g with blocks := HoonMap.put g.blocks o { b with body := ops ++ b.body } }, by simp [addOps, hd, e],
      Up.body rfl (Nat.le_refl _) (Nat.le_refl _) rfl (fun o' b' h => ?_) (fun o' h => ?_), rfl⟩
    · simp only [HoonMap.get_put]
      split
      · rename_i ho
        subst ho
        rw [e] at h
        cases h
        exact ⟨_, rfl, rfl, rfl⟩
      · exact ⟨b', h, rfl, rfl⟩
    · unfold HasB at h ⊢
      simp only [HoonMap.get_put] at h
      split at h
      · rename_i ho; rw [ho, e]; rfl
      · exact h

/-- **`+proxy` returns** where the lazy block has a tag (`~(got by tags)`); its register is the
counter. -/
theorem proxy_ret {g : Gen Map} {o : Nat} (ht : HasT g o) (r : Nat) :
    Ret (proxy r o : CM Map Nat) g fun p g' => p = g.re ∧ Up g g' ∧ g'.re = g.re + 1 := by
  by_cases hd : g.drop = true
  · exact ⟨g.re, { g with re := g.re + 1 }, by simp [proxy, hd], rfl,
      Up.of_eq rfl (Nat.le_succ _) (Nat.le_refl _) rfl rfl, rfl⟩
  · obtain ⟨t, e⟩ := Option.isSome_iff_exists.mp ht
    exact ⟨g.re, { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, t) }, by simp [proxy, hd, e], rfl,
      Up.of_eq rfl (Nat.le_succ _) (Nat.le_refl _) rfl rfl, rfl⟩

/-- **`+emit` returns** the label counter, in `%run` mode with its block there: the block itself,
every other block as it was. -/
theorem emit_ret (b : Blob) {g : Gen Map} (hd : g.drop = false) :
    Ret (emit b : CM Map Nat) g fun o g' =>
      o = g.bo ∧ Up g g' ∧ HasB g' o ∧ g'.re = g.re ∧ g'.bo = g.bo + 1 ∧ g'.tags = g.tags ∧
        HoonMap.get g'.blocks g.bo = some b ∧ ∀ o', o' ≠ g.bo → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o' := by
  refine ⟨g.bo, _, emit_apply b g, rfl, ?_⟩
  rcases g with ⟨re, bo, id, drop, blocks, tags, cond⟩
  simp only at hd
  subst hd
  have hne : ∀ o', o' ≠ bo → HoonMap.get (HoonMap.put blocks bo b) o' = HoonMap.get blocks o' := fun o' h => by
    simp only [HoonMap.get_put, if_neg h]
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · refine Up.step (Up.refl _) (k := bo) (Nat.le_refl _) rfl (Nat.le_refl _) (Nat.le_succ _) (fun o' h => ?_)
      (fun o' h => ?_) (fun o' h => ?_) (fun _ h => h) (fun _ h => Or.inl h)
    · unfold HasB at h ⊢
      simp only [Gen.emitted, Bool.false_eq_true, if_false, HoonMap.get_put]
      split
      · rfl
      · exact h
    · simp only [Gen.emitted, Bool.false_eq_true, if_false]
      exact hne o' (Nat.ne_of_lt h)
    · unfold HasB at h ⊢
      simp only [Gen.emitted, Bool.false_eq_true, if_false, HoonMap.get_put] at h
      split at h
      · rename_i e; exact Or.inr (by simp only [Gen.emitted]; omega)
      · exact Or.inl h
  · unfold HasB
    simp only [Gen.emitted, Bool.false_eq_true, if_false, HoonMap.get_put, if_true, Option.isSome_some]
  · simp only [Gen.emitted, Bool.false_eq_true, if_false, HoonMap.get_put, if_true]
  · simp only [Gen.emitted, Bool.false_eq_true, if_false]
    exact hne

/-! ## `+walk-lazy` -/

/-- **`P` at every node a walk visits**: the block and sure need at the top, and of every entry
(fork or bond, to any depth). -/
def Nodes (P : Nat → Sure S → Prop) (o : Nat) (l : Lazy S) : Prop := P o l.sure ∧ ∀ e ∈ entries l, P e.1 e.2.sure

theorem nodes_mono {P Q : Nat → Sure S → Prop} (h : ∀ o s, P o s → Q o s) {o : Nat} {l : Lazy S}
    (hn : Nodes P o l) : Nodes Q o l := ⟨h _ _ hn.1, fun e he => h _ _ (hn.2 e he)⟩

section Walk
variable {f : Nat → Sure S → CM Map Unit} {I : Gen Map → Prop} {P : Nat → Sure S → Prop}
  (hf : ∀ o s g, P o s → I g → Ret (f o s) g fun _ g' => I g')
include hf

mutual
/-- **`+walk-lazy` returns**, keeping an invariant `I` of the state, when its gate does at every
node with `P`. -/
theorem walkLazy_ret : ∀ (o : Nat) (l : Lazy S) (g : Gen Map), Nodes P o l → I g →
    Ret (walkLazy f o l) g fun _ g' => I g'
  | o, mk s fk bd, g, hn, hi => by
    unfold walkLazy
    refine Ret.bind (hf o s g hn.1 hi) fun _ g1 h1 => ?_
    split
    · exact Ret.pure h1
    · refine Ret.bind (walkForks_ret fk g1 (fun e he => hn.2 e (by
        simp only [entries, List.mem_append]; exact Or.inr he)) h1) fun _ g2 h2 => ?_
      exact walkBonds_ret bd g2 (fun e he => hn.2 e (by
        simp only [entries, List.mem_append]; exact Or.inl he)) h2

theorem walkForks_ret : ∀ (fk : List ((Nat × Lazy S) × (Nat × Lazy S))) (g : Gen Map),
    (∀ e ∈ forkEntries fk, P e.1 e.2.sure) → I g → Ret (walkForks f fk) g fun _ g' => I g'
  | [], g, _, hi => by unfold walkForks; exact Ret.pure hi
  | ((oy, y), (on, n)) :: rest, g, hn, hi => by
    unfold walkForks
    have hy : Nodes P oy y := ⟨hn (oy, y) (by simp [forkEntries]), fun e he => hn e (by simp [forkEntries, he])⟩
    have hnn : Nodes P on n := ⟨hn (on, n) (by simp [forkEntries]), fun e he => hn e (by simp [forkEntries, he])⟩
    refine Ret.bind (walkLazy_ret oy y g hy hi) fun _ g1 h1 => ?_
    refine Ret.bind (walkLazy_ret on n g1 hnn h1) fun _ g2 h2 => ?_
    exact walkForks_ret rest g2 (fun e he => hn e (by simp [forkEntries, he])) h2

theorem walkBonds_ret : ∀ (bd : List (Nat × Lazy S)) (g : Gen Map),
    (∀ e ∈ bondEntries bd, P e.1 e.2.sure) → I g → Ret (walkBonds f bd) g fun _ g' => I g'
  | [], g, _, hi => by unfold walkBonds; exact Ret.pure hi
  | (o, l) :: rest, g, hn, hi => by
    unfold walkBonds
    have hl : Nodes P o l := ⟨hn (o, l) (by simp [bondEntries]), fun e he => hn e (by simp [bondEntries, he])⟩
    refine Ret.bind (walkLazy_ret o l g hl hi) fun _ g1 h1 => ?_
    exact walkBonds_ret rest g1 (fun e he => hn e (by simp [bondEntries, he])) h1
end

end Walk

/-! ## `+kern`, `+kerf` -/

/-- **The gate of `+kern` returns** at a node whose sure need looks at no axis `0` and has its
registers below `r`, where the block is there and (unless it is the walk's own block) has a tag:
the state stays in `%run` mode above `g0`, `r` below the counter. -/
theorem kernGate_ret {g0 : Gen Map} {r o oLaz : Nat} {sur : Sure S} (hl : LokOK sur)
    (hr : ∀ x, NMem sur.ned x → x < r) (hb : HasB g0 oLaz) (ht : oLaz ≠ o → HasT g0 oLaz) {g : Gen Map}
    (hi : g.drop = false ∧ r < g.re ∧ Up g0 g) :
    Ret (kernGate (S := S) r o oLaz sur) g fun _ g' => g'.drop = false ∧ r < g'.re ∧ Up g0 g' := by
  obtain ⟨hd, hrg, hu⟩ := hi
  unfold kernGate
  refine Ret.bind (sureRequireLook_ret hl g) fun ned g1 h1 => ?_
  obtain ⟨o1, hm⟩ := h1
  have u1 : Up g0 g1 := hu.trans o1.up
  have d1 : g1.drop = false := o1.up.drop.trans hd
  have r1 : r < g1.re := Nat.lt_of_lt_of_le hrg o1.le
  have hb1 : ∀ x, NMem ned x → x < g1.re := fun x hx => by
    rcases hm x hx with h | h
    · exact Nat.lt_trans (hr x h) r1
    · exact h.2
  split
  · exact Ret.pure ⟨d1, r1, u1⟩
  · have src : Ret (if oLaz = o then Pure.pure r else proxy r oLaz : CM Map Nat) g1 fun s g2 =>
        ¬ NMem ned s ∧ s < g2.re ∧ (∀ x, NMem ned x → x < g2.re) ∧ g2.drop = false ∧ r < g2.re ∧ Up g0 g2 := by
      by_cases ho : oLaz = o
      · rw [if_pos ho]
        refine Ret.pure ⟨fun hx => ?_, r1, hb1, d1, r1, u1⟩
        rcases hm r hx with h | h
        · exact Nat.lt_irrefl _ (hr r h)
        · omega
      · rw [if_neg ho]
        refine (proxy_ret (u1.tags _ (ht ho)) r).mono fun p g2 h => ?_
        obtain ⟨rfl, u2, e2⟩ := h
        exact ⟨fun hx => Nat.lt_irrefl _ (hb1 _ hx), by omega, fun x hx => by have := hb1 x hx; omega,
          u2.drop.trans d1, by omega, u1.trans u2⟩
    refine Ret.bind src fun s g2 h2 => ?_
    obtain ⟨hs, s2, b2, d2, r2, u2⟩ := h2
    simp only [noSoft, Bool.false_eq_true, if_false]
    unfold kernNeed
    refine Ret.bind (kernLoop_ret ned s [] g2 hs b2 s2) fun ops g3 h3 => ?_
    have u3 : Up g0 g3 := u2.trans h3.up
    refine (addOps_ret (u3.blocks _ hb) ops).mono fun _ g4 h4 => ?_
    exact ⟨h4.1.drop.trans (h3.up.drop.trans d2), by have := h3.le; have := h4.2; omega, u3.trans h4.1⟩

/-- **`+kern` returns** at block `o` when no sure need of the lazy need looks at axis `0`, every
register of it is below the counter, block `o` and every entry's block are there, and every
entry's block has a tag.  Its register is the counter. -/
theorem kern_ret {o : Nat} {laz : Lazy S} {g : Gen Map} (hd : g.drop = false)
    (hn : Nodes (fun oL s => LokOK s ∧ (∀ x, NMem s.ned x → x < g.re) ∧ HasB g oL ∧ (oL ≠ o → HasT g oL)) o laz) :
    Ret (kern o laz : CM Map Nat) g fun r g' => r = g.re ∧ g'.drop = false ∧ g.re < g'.re ∧ Up g g' := by
  rw [kern_eq]
  refine Ret.bind (ret_re g) fun r g1 e => ?_
  obtain ⟨rfl, hg1⟩ := e
  have u0 : Up g g1 := by rw [hg1]; exact (OnlyRe.succ g).up
  have d1 : g1.drop = false := u0.drop.trans hd
  have r1 : g1.re = g.re + 1 := by rw [hg1]
  clear hg1
  refine Ret.bind (ret_get g1) fun x g1' e => ?_
  rw [e.1, e.2]
  simp only [d1, Bool.false_eq_true, if_false]
  refine Ret.bind (walkLazy_ret (I := fun g' => g'.drop = false ∧ g.re < g'.re ∧ Up g1 g')
    (P := fun oL s => LokOK s ∧ (∀ x, NMem s.ned x → x < g.re) ∧ HasB g1 oL ∧ (oL ≠ o → HasT g1 oL))
    (fun oL s g' hp hi => kernGate_ret hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hi) o laz g1
    (nodes_mono (fun oL s h => ⟨h.1, h.2.1, u0.blocks _ h.2.2.1, fun ho => u0.tags _ (h.2.2.2 ho)⟩) hn)
    ⟨d1, by omega, Up.refl _⟩) fun _ g2 h2 => ?_
  exact Ret.pure ⟨rfl, h2.1, h2.2.1, u0.trans h2.2.2⟩

/-- **`+kerf` returns** from a state in `%run` mode when no sure need of the lazy need looks at
axis `0`, every register of it is below the counter, and every entry's block is there and has a
tag.  Its block is the label counter and its register the register counter. -/
theorem kerf_ret {nex : NextL S} {g : Gen Map} (hd : g.drop = false)
    (hn : Nodes (fun _ s => LokOK s ∧ ∀ x, NMem s.ned x → x < g.re) 0 nex.laz)
    (hb : ∀ e ∈ entries nex.laz, HasB g e.1 ∧ HasT g e.1) :
    Ret (kerf nex : CM Map (Nat × Nat)) g fun p g' =>
      p = (g.bo, g.re) ∧ g'.drop = false ∧ Up g g' ∧ HasB g' g.bo ∧ g.re < g'.re := by
  unfold kerf
  refine Ret.bind (emit_ret _ hd) fun o g1 h1 => ?_
  obtain ⟨rfl, u1, b1, r1, -⟩ := h1
  have d1 : g1.drop = false := u1.drop.trans hd
  refine Ret.bind (kern_ret (o := g.bo) (laz := nex.laz) d1 ⟨⟨hn.1.1, by rw [r1]; exact hn.1.2, b1,
      fun h => absurd rfl h⟩, fun e he => ⟨(hn.2 e he).1, by rw [r1]; exact (hn.2 e he).2,
      u1.blocks _ (hb e he).1, fun _ => u1.tags _ (hb e he).2⟩⟩) fun r g2 h2 => ?_
  obtain ⟨rfl, d2, lt2, u2⟩ := h2
  exact Ret.pure ⟨by rw [r1], d2, u1.trans u2, u2.blocks _ b1, by omega⟩

/-! ## `+mede` -/

/-- `+crash-need` returns where the block is there. -/
theorem crashNeed_ret {g : Gen Map} {o : Nat} (hb : HasB g o) (atom : Sum Nat Nat) (ned : Need) :
    Ret (crashNeed o atom ned : CM Map Unit) g fun _ g' => Up g g' := by
  unfold crashNeed
  cases atom with
  | inr p => exact (addOps_ret hb _).mono fun _ _ h => h.1
  | inl n =>
    refine Ret.bind (ret_re g) fun r g1 e => ?_
    obtain ⟨rfl, rfl⟩ := e
    exact (addOps_ret (g := { g with re := g.re + 1 }) hb _).mono fun _ _ h => (OnlyRe.succ g).up.trans h.1

/-- The loop of `+mede` returns where the block is there. -/
theorem medeLoop_ret (o : Nat) : ∀ (ned : Need) (som : Noun) (g : Gen Map), HasB g o →
    Ret (medeLoop o som ned : CM Map Unit) g fun _ g' => Up g g' := by
  intro ned
  induction ned with
  | none => intro som g _; unfold medeLoop; exact Ret.pure (Up.refl g)
  | this r => intro som g hb; unfold medeLoop; exact (addOps_ret hb _).mono fun _ _ h => h.1
  | pair p q ihp ihq =>
    intro som g hb
    cases som with
    | atom n => unfold medeLoop; exact crashNeed_ret hb _ _
    | cell a b =>
      unfold medeLoop
      refine Ret.bind (ihp a g hb) fun _ g1 u1 => ?_
      exact (ihq b g1 (u1.blocks _ hb)).mono fun _ _ u2 => u1.trans u2
  | both r h t ihh iht =>
    intro som g hb
    cases som with
    | atom n => unfold medeLoop; exact crashNeed_ret hb _ _
    | cell a b =>
      unfold medeLoop
      refine Ret.bind (addOps_ret hb _) fun _ g1 u1 => ?_
      refine Ret.bind (ihh a g1 (u1.1.blocks _ hb)) fun _ g2 u2 => ?_
      exact (iht b g2 (u2.blocks _ (u1.1.blocks _ hb))).mono fun _ _ u3 => (u1.1.trans u2).trans u3

/-- **`+mede` returns** from a state in `%run` mode when no sure need of the lazy need looks at
axis `0` and every entry's block is there.  Its block is the label counter. -/
theorem medeL_ret (th : Jmp) (som : Noun) {laz : Lazy S} {g : Gen Map} (hd : g.drop = false)
    (hn : Nodes (fun _ s => LokOK s) 0 laz) (hb : ∀ e ∈ entries laz, HasB g e.1) :
    Ret (medeL th som laz : CM Map Nat) g fun o g' => o = g.bo ∧ g'.drop = false ∧ Up g g' ∧ HasB g' g.bo := by
  unfold medeL
  refine Ret.bind (emit_ret _ hd) fun o g1 h1 => ?_
  obtain ⟨rfl, u1, b1, r1, -⟩ := h1
  have d1 : g1.drop = false := u1.drop.trans hd
  refine Ret.bind (ret_get g1) fun x g1' e => ?_
  rw [e.1, e.2]
  simp only [d1, Bool.false_eq_true, if_false]
  refine Ret.bind (walkLazy_ret (I := fun g' => g'.drop = false ∧ Up g1 g') (P := fun oL s => LokOK s ∧ HasB g1 oL)
    (fun oL s g' hp hi => ?_) g.bo laz g1 ⟨⟨hn.1, b1⟩, fun e he => ⟨hn.2 e he, u1.blocks _ (hb e he)⟩⟩
    ⟨d1, Up.refl _⟩) fun _ g2 h2 => ?_
  · refine Ret.bind (sureRequireLook_ret hp.1 g') fun ned g3 h3 => ?_
    have u3 : Up g1 g3 := hi.2.trans h3.1.up
    refine (medeLoop_ret oL ned som g3 (u3.blocks _ hp.2)).mono fun _ g4 u4 => ?_
    exact ⟨u4.drop.trans (h3.1.up.drop.trans hi.1), u3.trans u4⟩
  · exact Ret.pure ⟨rfl, h2.1, u1.trans h2.2, h2.2.blocks _ b1⟩

/-! ## `+collapse-lazy-atom` -/

/-- **The gate of `+collapse-lazy-atom` returns** at a node whose sure need looks at no axis
`0`, where the block is there and (unless it is the walk's own block) has a tag. -/
theorem collapseGate_ret {g0 : Gen Map} {r o oLaz : Nat} {sur : Sure S} (hl : LokOK sur) (hb : HasB g0 oLaz)
    (ht : oLaz ≠ o → HasT g0 oLaz) {g : Gen Map} (hi : g.drop = false ∧ Up g0 g) :
    Ret (collapseGate (S := S) r o oLaz sur) g fun _ g' => g'.drop = false ∧ Up g0 g' := by
  obtain ⟨hd, hu⟩ := hi
  unfold collapseGate
  refine Ret.bind (sureRequireLook_ret hl g) fun ned g1 h1 => ?_
  have u1 : Up g0 g1 := hu.trans h1.1.up
  have d1 : g1.drop = false := h1.1.up.drop.trans hd
  have src : Ret (if oLaz = o then Pure.pure r else proxy r oLaz : CM Map Nat) g1 fun _ g2 =>
      g2.drop = false ∧ Up g0 g2 := by
    by_cases ho : oLaz = o
    · rw [if_pos ho]; exact Ret.pure ⟨d1, u1⟩
    · rw [if_neg ho]
      exact (proxy_ret (u1.tags _ (ht ho)) r).mono fun p g2 h => ⟨h.2.1.drop.trans d1, u1.trans h.2.1⟩
  split
  · exact Ret.pure ⟨d1, u1⟩
  · split
    · exact Ret.pure ⟨d1, u1⟩
    · refine Ret.bind src fun s g2 h2 => ?_
      exact (addOps_ret (h2.2.blocks _ hb) _).mono fun _ g3 h3 => ⟨h3.1.drop.trans h2.1, h2.2.trans h3.1⟩
  · refine Ret.bind src fun s g2 h2 => ?_
    exact (crashNeed_ret (h2.2.blocks _ hb) _ _).mono fun _ g3 h3 => ⟨h3.drop.trans h2.1, h2.2.trans h3⟩

/-- **`+collapse-lazy-atom` returns** from a state in `%run` mode when the jump passes no
argument, no sure need of the lazy need looks at axis `0`, the jump's block is there, and every
entry's block is there and has a tag. -/
theorem collapse_ret {nex : NextL S} {g : Gen Map} (hd : g.drop = false) (ha : nex.th.args = [])
    (hn : Nodes (fun _ s => LokOK s) 0 nex.laz) (hth : HasB g nex.th.there)
    (hb : ∀ e ∈ entries nex.laz, HasB g e.1 ∧ HasT g e.1) :
    Ret (collapseLazyAtomL nex : CM Map (Option (Nat × Nat))) g fun _ g' => g'.drop = false ∧ Up g g' := by
  unfold collapseLazyAtomL
  rw [if_neg (by simp [ha])]
  split
  · exact Ret.pure ⟨hd, Up.refl g⟩
  · refine Ret.bind (sureRequireLook_ret hn.1 g) fun ned g1 h1 => ?_
    have u1 : Up g g1 := h1.1.up
    have d1 : g1.drop = false := u1.drop.trans hd
    refine Ret.bind (Q := fun p g2 => g2.drop = false ∧ Up g g2 ∧ HasB g2 p.2) ?pick fun p g2 h2 => ?rest
    case pick =>
      split
      · exact Ret.pure ⟨d1, u1, u1.blocks _ hth⟩
      · refine Ret.bind (ret_re g1) fun r g2 e => ?_
        rw [e.1, e.2]
        exact Ret.pure ⟨d1, u1.trans (OnlyRe.succ g1).up, u1.blocks _ hth⟩
      · refine Ret.bind (ret_re g1) fun r g2 e => ?_
        rw [e.1, e.2]
        refine Ret.bind (emit_ret _ (g := { g1 with re := g1.re + 1 }) d1) fun o g3 h3 => ?_
        obtain ⟨rfl, u3, b3, -⟩ := h3
        exact Ret.pure ⟨u3.drop.trans d1, (u1.trans (OnlyRe.succ g1).up).trans u3, b3⟩
      · refine Ret.bind (emit_ret _ d1) fun o g3 h3 => ?_
        obtain ⟨rfl, u3, b3, -⟩ := h3
        exact Ret.pure ⟨u3.drop.trans d1, u1.trans u3, b3⟩
    obtain ⟨r, there⟩ := p
    obtain ⟨d2, u2, b2⟩ := h2
    refine Ret.bind (ret_get g2) fun x g2' e => ?_
    rw [e.1, e.2]
    simp only [d2, Bool.false_eq_true, if_false]
    have he : entries (mk (⟨Need.this r, nex.laz.sure.lok⟩ : Sure S) nex.laz.fork nex.laz.bond) = entries nex.laz := by
      cases nex.laz; rfl
    refine Ret.bind (walkLazy_ret (I := fun g' => g'.drop = false ∧ Up g2 g')
      (P := fun oL s => LokOK s ∧ HasB g2 oL ∧ (oL ≠ there → HasT g2 oL))
      (fun oL s g' hp hi => collapseGate_ret hp.1 hp.2.1 hp.2.2 hi) there _ g2
      ⟨⟨hn.1, b2, fun h => absurd rfl h⟩, fun e hm => by
        rw [he] at hm
        exact ⟨hn.2 e hm, u2.blocks _ (hb e hm).1, fun _ => u2.tags _ (hb e hm).2⟩⟩
      ⟨d2, Up.refl _⟩) fun _ g3 h3 => ?_
    exact Ret.pure ⟨h3.1, u2.trans h3.2⟩

/-! ## `+compile-unary` after the run -/

/-- **What a run's result has to meet for `+kerf` at the top** (the first half of step 5): the
state is in `%run` mode, no sure need of the result looks at axis `0`, its registers are below
the counter, and the block of every entry is there and has a tag. -/
structure KerfPre (g : Gen Map) (nex : NextL S) : Prop where
  drop : g.drop = false
  nodes : Nodes (fun _ s => LokOK s ∧ ∀ x, NMem s.ned x → x < g.re) 0 nex.laz
  labs : ∀ e ∈ entries nex.laz, HasB g e.1 ∧ HasT g e.1

/-- **`+compile-unary` on a run `R` answers** when the run on `%done` returns a result with
`KerfPre`, and `+to-straight` returns on what `+kerf` leaves: `+kerf` itself returns
(`kerf_ret`). -/
theorem finishLUR_isSome [HoonMapKeys Map] {R : Nomm → CGoalL S → List Nat → CM Map (NextL S)} {nm : Nomm}
    {nex : NextL S} {g1 : Gen Map} (hr : R nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1))
    (hk : KerfPre g1 nex)
    (hs : ∀ (o sub : Nat) (g2 : Gen Map), kerf nex g1 = some ((o, sub), g2) →
      (toStraightF g2.cond g2.blocks (Need.this sub) o).isSome = true) :
    (finishLUR R nm).isSome = true := by
  obtain ⟨p, g2, e2, -⟩ := kerf_ret hk.drop hk.nodes hk.labs
  obtain ⟨o, sub⟩ := p
  unfold finishLUR
  rw [hr, Option.bind_some]
  show ((kerf nex g1).bind _).isSome = true
  rw [e2, Option.bind_some]
  exact hs o sub g2 e2

end Comp
end SkaModel
end Formalization
