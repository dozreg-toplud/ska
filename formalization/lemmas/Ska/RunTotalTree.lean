import lemmas.Ska.RunTotal
import lemmas.Ska.CompBelowRun
import lemmas.Ska.CompLeapTwice

/-!
# The arms of `+run` that rebuild a lazy need return: `+split`, `+into`, `+copy`, `+from`, `+past`
(track T, README Gaps 34)

Step 3 of `MonoRunTotal` for the arms that walk a lazy need and return another.  They are stated
on ONE predicate of a lazy need, for every `S` and `Map`:

* **`LWf Ps Pl π l`**: every sure need of `l` (to any depth) meets `Ps`, every label of a fork or
  a bond meets `Pl`, and every fork's no label is `π` of its yes label.  The last is what
  `+copy-lazy` asserts when it merges two forks at one yes label (`?> =(o.n.i o.n.u)`): it holds
  because the two labels of a fork are made together, and `π` is the record of it.
  `lwf_mk`, `fwf_iff`, `bwf_iff` (node by node), `LWf.mono`, `lwf_prune`, `lwf_nodes` (the walks'
  `Nodes` and the labels of `entries`).
* `SOK k s`: a sure need that looks at no axis `0` with its registers below `k`.
* **`splitL_ret`**, **`intoL_ret`** (axis not `0`), **`copyL_ret`**: each returns from a state in
  `%run` mode where its block is there and every label has a block, with results that are `LWf`
  again at the new counter (the same labels, the same `π`).
* **`fromL_wf`**: `+from` at an axis of at least `2` keeps `LWf`.
* `pastL_ret`, `pastIfL_ret`, `lazyBound_ret`: the parked need is `LWf` with the new block as a
  label (`Lab`: there, tagged, below the label counter).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Well-formed lazy needs -/

mutual
/-- **Every sure need meets `Ps`, every label meets `Pl`, every fork's no label is `π` of its yes
label**, to any depth. -/
def LWf (Ps : Sure S → Prop) (Pl : Nat → Prop) (π : Nat → Nat) : Lazy S → Prop
  | mk s f b => Ps s ∧ FWf Ps Pl π f ∧ BWf Ps Pl π b

/-- The same over the forks. -/
def FWf (Ps : Sure S → Prop) (Pl : Nat → Prop) (π : Nat → Nat) : List (ForkE S) → Prop
  | [] => True
  | ((oy, y), (on, n)) :: rest =>
    (Pl oy ∧ Pl on ∧ on = π oy) ∧ LWf Ps Pl π y ∧ LWf Ps Pl π n ∧ FWf Ps Pl π rest

/-- The same over the bonds. -/
def BWf (Ps : Sure S → Prop) (Pl : Nat → Prop) (π : Nat → Nat) : List (Nat × Lazy S) → Prop
  | [] => True
  | (o, l) :: rest => Pl o ∧ LWf Ps Pl π l ∧ BWf Ps Pl π rest
end

section Wf
variable {Ps : Sure S → Prop} {Pl : Nat → Prop} {π : Nat → Nat}

theorem lwf_mk (s : Sure S) (f : List (ForkE S)) (b : List (Nat × Lazy S)) :
    LWf Ps Pl π (mk s f b) ↔ Ps s ∧ FWf Ps Pl π f ∧ BWf Ps Pl π b := by rw [LWf]

theorem lwf_iff (l : Lazy S) : LWf Ps Pl π l ↔ Ps l.sure ∧ FWf Ps Pl π l.fork ∧ BWf Ps Pl π l.bond := by
  cases l; rw [LWf]; exact Iff.rfl

/-- One fork of a well-formed need. -/
def FOK (Ps : Sure S → Prop) (Pl : Nat → Prop) (π : Nat → Nat) (e : ForkE S) : Prop :=
  (Pl e.1.1 ∧ Pl e.2.1 ∧ e.2.1 = π e.1.1) ∧ LWf Ps Pl π e.1.2 ∧ LWf Ps Pl π e.2.2

theorem fwf_iff : ∀ f : List (ForkE S), FWf Ps Pl π f ↔ ∀ e ∈ f, FOK Ps Pl π e
  | [] => by rw [FWf]; simp
  | ((oy, y), (on, n)) :: rest => by
    rw [FWf, fwf_iff rest]
    simp only [List.mem_cons, forall_eq_or_imp, FOK, and_assoc]

theorem bwf_iff : ∀ b : List (Nat × Lazy S), BWf Ps Pl π b ↔ ∀ e ∈ b, Pl e.1 ∧ LWf Ps Pl π e.2
  | [] => by rw [BWf]; simp
  | (o, l) :: rest => by
    rw [BWf, bwf_iff rest]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

theorem lwf_ofSure {s : Sure S} (h : Ps s) : LWf Ps Pl π (ofSure s) := by
  unfold ofSure
  rw [lwf_mk, fwf_iff, bwf_iff]
  exact ⟨h, fun _ he => absurd he List.not_mem_nil, fun _ he => absurd he List.not_mem_nil⟩

mutual
/-- `LWf` grows with its predicates, and with `π` where the two agree on the labels. -/
theorem LWf.mono {Ps' : Sure S → Prop} {Pl' : Nat → Prop} {π' : Nat → Nat} (hs : ∀ s, Ps s → Ps' s)
    (hl : ∀ o, Pl o → Pl' o) (hp : ∀ o, Pl o → π' o = π o) : ∀ l : Lazy S, LWf Ps Pl π l → LWf Ps' Pl' π' l
  | mk s f b, h => by
    rw [LWf] at h ⊢
    exact ⟨hs s h.1, FWf.mono hs hl hp f h.2.1, BWf.mono hs hl hp b h.2.2⟩

theorem FWf.mono {Ps' : Sure S → Prop} {Pl' : Nat → Prop} {π' : Nat → Nat} (hs : ∀ s, Ps s → Ps' s)
    (hl : ∀ o, Pl o → Pl' o) (hp : ∀ o, Pl o → π' o = π o) :
    ∀ f : List (ForkE S), FWf Ps Pl π f → FWf Ps' Pl' π' f
  | [], _ => by rw [FWf]; trivial
  | ((oy, y), (on, n)) :: rest, h => by
    rw [FWf] at h ⊢
    exact ⟨⟨hl _ h.1.1, hl _ h.1.2.1, by rw [hp _ h.1.1]; exact h.1.2.2⟩, LWf.mono hs hl hp y h.2.1,
      LWf.mono hs hl hp n h.2.2.1, FWf.mono hs hl hp rest h.2.2.2⟩

theorem BWf.mono {Ps' : Sure S → Prop} {Pl' : Nat → Prop} {π' : Nat → Nat} (hs : ∀ s, Ps s → Ps' s)
    (hl : ∀ o, Pl o → Pl' o) (hp : ∀ o, Pl o → π' o = π o) :
    ∀ b : List (Nat × Lazy S), BWf Ps Pl π b → BWf Ps' Pl' π' b
  | [], _ => by rw [BWf]; trivial
  | (o, l) :: rest, h => by
    rw [BWf] at h ⊢
    exact ⟨hl _ h.1, LWf.mono hs hl hp l h.2.1, BWf.mono hs hl hp rest h.2.2⟩
end

/-- `+lazy-prune` keeps `LWf`. -/
theorem lwf_prune {l : Lazy S} (h : LWf Ps Pl π l) : LWf Ps Pl π (lazyPrune l) := by
  rw [lwf_iff] at h
  unfold lazyPrune
  rw [lwf_mk, fwf_iff, bwf_iff]
  exact ⟨h.1, fun e he => (fwf_iff _).mp h.2.1 e (List.mem_filter.mp he).1,
    fun e he => (bwf_iff _).mp h.2.2 e (List.mem_filter.mp he).1⟩

mutual
/-- **The nodes and the labels of a well-formed need**: every sure need a walk visits meets `Ps`,
every entry's label meets `Pl`. -/
theorem lwf_nodes : ∀ l : Lazy S, LWf Ps Pl π l → Ps l.sure ∧ ∀ e ∈ entries l, Pl e.1 ∧ Ps e.2.sure
  | mk s f b, h => by
    rw [LWf] at h
    refine ⟨h.1, fun e he => ?_⟩
    simp only [entries, List.mem_append] at he
    rcases he with he | he
    · exact bwf_nodes b h.2.2 e he
    · exact fwf_nodes f h.2.1 e he

theorem fwf_nodes : ∀ f : List (ForkE S), FWf Ps Pl π f → ∀ e ∈ forkEntries f, Pl e.1 ∧ Ps e.2.sure
  | [], _, e, he => by simp [forkEntries] at he
  | ((oy, y), (on, n)) :: rest, h, e, he => by
    rw [FWf] at h
    simp only [forkEntries, List.mem_append, List.mem_cons] at he
    rcases he with ((he | he) | (he | he)) | he
    · rw [he]; exact ⟨h.1.1, (lwf_nodes y h.2.1).1⟩
    · exact (lwf_nodes y h.2.1).2 e he
    · rw [he]; exact ⟨h.1.2.1, (lwf_nodes n h.2.2.1).1⟩
    · exact (lwf_nodes n h.2.2.1).2 e he
    · exact fwf_nodes rest h.2.2.2 e he

theorem bwf_nodes : ∀ b : List (Nat × Lazy S), BWf Ps Pl π b → ∀ e ∈ bondEntries b, Pl e.1 ∧ Ps e.2.sure
  | [], _, e, he => by simp [bondEntries] at he
  | (o, l) :: rest, h, e, he => by
    rw [BWf] at h
    simp only [bondEntries, List.mem_append, List.mem_cons] at he
    rcases he with (he | he) | he
    · rw [he]; exact ⟨h.1, (lwf_nodes l h.2.1).1⟩
    · exact (lwf_nodes l h.2.1).2 e he
    · exact bwf_nodes rest h.2.2 e he
end

end Wf

/-- **A sure need that looks at no axis `0`, its registers below `k`.** -/
def SOK (k : Nat) (s : Sure S) : Prop := LokOK s ∧ NB k s.ned

theorem SOK.mono {k k' : Nat} {s : Sure S} (h : SOK k s) (hk : k ≤ k') : SOK k' s := ⟨h.1, h.2.mono hk⟩

theorem sok_bunt (k : Nat) : SOK k (Sure.bunt : Sure S) :=
  ⟨fun y hy => absurd hy (HoonSet.mem_empty y), nb_none k⟩

theorem sok_reg {k r : Nat} (h : r < k) : SOK k (lazyReg r : Sure S) :=
  ⟨fun y hy => absurd hy (HoonSet.mem_empty y), nb_this h⟩

theorem keeps_up_re {g g' : Gen Map} (h : Keeps g g') : g.re ≤ g'.re := h.le

/-! ## `+split` -/

theorem splitLok_fold : ∀ (l : List Nat) (h t : S), (∀ y ∈ l, y ≠ 0) → (∀ y ∈ HoonSet.toList h, y ≠ 0) →
    (∀ y ∈ HoonSet.toList t, y ≠ 0) →
    ∃ h' t', l.foldl (fun acc axe => acc.bind fun ((h, t) : S × S) =>
        if axe = 0 then Option.none
        else if axe = 1 ∨ axe = 2 ∨ axe = 3 then some (h, t)
        else if cap axe = 2 then some (HoonSet.put h (mas axe), t)
        else some (h, HoonSet.put t (mas axe))) (some (h, t)) = some (h', t') ∧
      (∀ y ∈ HoonSet.toList h', y ≠ 0) ∧ ∀ y ∈ HoonSet.toList t', y ≠ 0
  | [], h, t, _, hh, ht => ⟨h, t, rfl, hh, ht⟩
  | a :: l, h, t, hl, hh, ht => by
    have a0 : a ≠ 0 := hl a List.mem_cons_self
    have hl' : ∀ y ∈ l, y ≠ 0 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons, Option.bind_some, a0, ↓reduceIte]
    by_cases h123 : a = 1 ∨ a = 2 ∨ a = 3
    · simp only [h123, ↓reduceIte]
      exact splitLok_fold l h t hl' hh ht
    · have hm : mas a ≠ 0 := by have := mas_ge2 (a := a) (by omega); omega
      simp only [h123, ↓reduceIte]
      by_cases hc : cap a = 2
      · simp only [hc, ↓reduceIte]
        exact splitLok_fold l _ t hl' (fun y hy => by
          rcases (HoonSet.mem_put _ _ _).mp hy with e | e
          · rw [e]; exact hm
          · exact hh y e) ht
      · simp only [hc, ↓reduceIte]
        exact splitLok_fold l h _ hl' hh (fun y hy => by
          rcases (HoonSet.mem_put _ _ _).mp hy with e | e
          · rw [e]; exact hm
          · exact ht y e)

/-- `+must` returns; only `re` grows. -/
theorem must_ret (ned : Need) (g : Gen Map) : Ret (must ned : CM Map (Nat × Need)) g fun _ g' => OnlyRe g g' := by
  cases ned with
  | both r h t => exact Ret.pure (OnlyRe.refl g)
  | this r => exact Ret.pure (OnlyRe.refl g)
  | pair p q => exact ⟨_, _, rfl, OnlyRe.succ g⟩
  | none => exact ⟨_, _, rfl, OnlyRe.succ g⟩

/-- `+split-need` returns where the block is there. -/
theorem splitNeed_ret {g : Gen Map} {o : Nat} (hb : HasB g o) (ned : Need) :
    Ret (splitNeed ned o : CM Map (Need × Need)) g fun _ g' => Up g g' := by
  cases ned with
  | pair p q => exact Ret.pure (Up.refl g)
  | none => exact Ret.pure (Up.refl g)
  | this r =>
    unfold splitNeed
    refine Ret.bind (ret_re g) fun h g1 e => ?_
    rw [e.2]
    refine Ret.bind (ret_re _) fun t g2 e2 => ?_
    rw [e2.2]
    refine Ret.bind (addOps_ret (g := { { g with re := g.re + 1 } with re := g.re + 1 + 1 }) hb _) fun _ g3 h3 => ?_
    exact Ret.pure (((OnlyRe.succ g).up.trans (OnlyRe.succ _).up).trans h3.1)
  | both r h t =>
    unfold splitNeed
    refine Ret.bind (must_ret h g) fun hed g1 h1 => ?_
    refine Ret.bind (must_ret t g1) fun tel g2 h2 => ?_
    have u2 : Up g g2 := h1.up.trans h2.up
    refine Ret.bind (addOps_ret (u2.blocks _ hb) _) fun _ g3 h3 => ?_
    exact Ret.pure (u2.trans h3.1)

/-- **`+split-sure` returns** where the block is there and the need looks at no axis `0`. -/
theorem splitSure_ret {g : Gen Map} {o : Nat} {s : Sure S} (hb : HasB g o) (hs : SOK g.re s) :
    Ret (splitSure s o : CM Map (Sure S × Sure S)) g fun p g' => Up g g' ∧ SOK g'.re p.1 ∧ SOK g'.re p.2 := by
  obtain ⟨lh, lt, el, hh, ht⟩ := splitLok_fold (HoonSet.toList s.lok) (HoonSet.empty : S) HoonSet.empty hs.1
    (fun y hy => absurd hy (HoonSet.mem_empty y)) (fun y hy => absurd hy (HoonSet.mem_empty y))
  obtain ⟨⟨nh, nt⟩, g', e, u⟩ := splitNeed_ret hb s.ned
  obtain ⟨_, n1, n2⟩ := keeps_splitNeed hs.2 e
  refine ⟨(⟨nh, lh⟩, ⟨nt, lt⟩), g', ?_, u, ⟨hh, n1⟩, ⟨ht, n2⟩⟩
  unfold splitSure splitLok
  rw [el, Option.bind_some, e]
  rfl

section Split
variable {Pl : Nat → Prop} {π : Nat → Nat}

mutual
/-- **The loop of `+split` returns** where its block and the block of every label are there,
with two halves that are `LWf` again. -/
theorem splitLoop_ret : ∀ (l : Lazy S) (o : Nat) (g : Gen Map), HasB g o → (∀ o, Pl o → HasB g o) →
    LWf (SOK g.re) Pl π l →
    Ret (splitLoop l o) g fun p g' => Up g g' ∧ LWf (SOK g'.re) Pl π p.1 ∧ LWf (SOK g'.re) Pl π p.2
  | mk s f b, o, g, hb, hp, hw => by
    rw [LWf] at hw
    obtain ⟨hs, hf, hbd⟩ := hw
    unfold splitLoop
    refine Ret.bind (splitSure_ret hb hs) fun p g1 h1 => ?_
    obtain ⟨sh, st⟩ := p
    obtain ⟨u1, a1, b1⟩ := h1
    by_cases hfb : (f.isEmpty && b.isEmpty) = true
    · simp only [hfb, ↓reduceIte]
      exact Ret.pure ⟨u1, lwf_ofSure a1, lwf_ofSure b1⟩
    · simp only [hfb, ↓reduceIte]
      have m1 : ∀ s : Sure S, SOK g.re s → SOK g1.re s := fun s h => h.mono u1.re
      refine Ret.bind (splitForks_ret f g1 (fun o h => u1.blocks _ (hp o h))
        (FWf.mono m1 (fun _ h => h) (fun _ _ => rfl) f hf)) fun pf g2 h2 => ?_
      obtain ⟨fh, ft⟩ := pf
      obtain ⟨u2, a2, b2⟩ := h2
      have m2 : ∀ s : Sure S, SOK g.re s → SOK g2.re s := fun s h => h.mono (Nat.le_trans u1.re u2.re)
      refine Ret.bind (splitBonds_ret b g2 (fun o h => u2.blocks _ (u1.blocks _ (hp o h)))
        (BWf.mono m2 (fun _ h => h) (fun _ _ => rfl) b hbd)) fun pb g3 h3 => ?_
      obtain ⟨bh, bt⟩ := pb
      obtain ⟨u3, a3, b3⟩ := h3
      have m3 : ∀ s : Sure S, SOK g2.re s → SOK g3.re s := fun s h => h.mono u3.re
      have m13 : ∀ s : Sure S, SOK g1.re s → SOK g3.re s := fun s h => h.mono (Nat.le_trans u2.re u3.re)
      refine Ret.pure ⟨(u1.trans u2).trans u3, lwf_prune ?_, lwf_prune ?_⟩
      · rw [lwf_mk]; exact ⟨m13 _ a1, FWf.mono m3 (fun _ h => h) (fun _ _ => rfl) _ a2, a3⟩
      · rw [lwf_mk]; exact ⟨m13 _ b1, FWf.mono m3 (fun _ h => h) (fun _ _ => rfl) _ b2, b3⟩

theorem splitForks_ret : ∀ (f : List (ForkE S)) (g : Gen Map), (∀ o, Pl o → HasB g o) →
    FWf (SOK g.re) Pl π f →
    Ret (splitForks f) g fun p g' => Up g g' ∧ FWf (SOK g'.re) Pl π p.1 ∧ FWf (SOK g'.re) Pl π p.2
  | [], g, _, _ => by
    unfold splitForks
    exact Ret.pure ⟨Up.refl g, by rw [FWf]; trivial, by rw [FWf]; trivial⟩
  | ((oy, y), (on, n)) :: rest, g, hp, hw => by
    rw [FWf] at hw
    obtain ⟨hl, hy, hn, hr⟩ := hw
    unfold splitForks
    refine Ret.bind (splitLoop_ret y oy g (hp _ hl.1) hp hy) fun py g1 h1 => ?_
    obtain ⟨yh, yt⟩ := py
    obtain ⟨u1, a1, b1⟩ := h1
    have hp1 : ∀ o, Pl o → HasB g1 o := fun o h => u1.blocks _ (hp o h)
    refine Ret.bind (splitLoop_ret n on g1 (hp1 _ hl.2.1) hp1
      (LWf.mono (fun s h => h.mono u1.re) (fun _ h => h) (fun _ _ => rfl) n hn)) fun pn g2 h2 => ?_
    obtain ⟨nh, nt⟩ := pn
    obtain ⟨u2, a2, b2⟩ := h2
    have hp2 : ∀ o, Pl o → HasB g2 o := fun o h => u2.blocks _ (hp1 o h)
    refine Ret.bind (splitForks_ret rest g2 hp2
      (FWf.mono (fun s h => h.mono (Nat.le_trans u1.re u2.re)) (fun _ h => h) (fun _ _ => rfl) rest hr))
      fun pr g3 h3 => ?_
    obtain ⟨rh, rt⟩ := pr
    obtain ⟨u3, a3, b3⟩ := h3
    have m13 : ∀ s : Sure S, SOK g1.re s → SOK g3.re s := fun s h => h.mono (Nat.le_trans u2.re u3.re)
    have m23 : ∀ s : Sure S, SOK g2.re s → SOK g3.re s := fun s h => h.mono u3.re
    refine Ret.pure ⟨(u1.trans u2).trans u3, ?_, ?_⟩
    · rw [FWf]
      exact ⟨hl, LWf.mono m13 (fun _ h => h) (fun _ _ => rfl) _ a1, LWf.mono m23 (fun _ h => h) (fun _ _ => rfl) _ a2, a3⟩
    · rw [FWf]
      exact ⟨hl, LWf.mono m13 (fun _ h => h) (fun _ _ => rfl) _ b1, LWf.mono m23 (fun _ h => h) (fun _ _ => rfl) _ b2, b3⟩

theorem splitBonds_ret : ∀ (b : List (Nat × Lazy S)) (g : Gen Map), (∀ o, Pl o → HasB g o) →
    BWf (SOK g.re) Pl π b →
    Ret (splitBonds b) g fun p g' => Up g g' ∧ BWf (SOK g'.re) Pl π p.1 ∧ BWf (SOK g'.re) Pl π p.2
  | [], g, _, _ => by
    unfold splitBonds
    exact Ret.pure ⟨Up.refl g, by rw [BWf]; trivial, by rw [BWf]; trivial⟩
  | (o, l) :: rest, g, hp, hw => by
    rw [BWf] at hw
    obtain ⟨hl, hy, hr⟩ := hw
    unfold splitBonds
    refine Ret.bind (splitLoop_ret l o g (hp _ hl) hp hy) fun pl g1 h1 => ?_
    obtain ⟨lh, lt⟩ := pl
    obtain ⟨u1, a1, b1⟩ := h1
    have hp1 : ∀ o, Pl o → HasB g1 o := fun o h => u1.blocks _ (hp o h)
    refine Ret.bind (splitBonds_ret rest g1 hp1
      (BWf.mono (fun s h => h.mono u1.re) (fun _ h => h) (fun _ _ => rfl) rest hr)) fun pr g2 h2 => ?_
    obtain ⟨rh, rt⟩ := pr
    obtain ⟨u2, a2, b2⟩ := h2
    have m12 : ∀ s : Sure S, SOK g1.re s → SOK g2.re s := fun s h => h.mono u2.re
    refine Ret.pure ⟨u1.trans u2, ?_, ?_⟩
    · rw [BWf]; exact ⟨hl, LWf.mono m12 (fun _ h => h) (fun _ _ => rfl) _ a1, a2⟩
    · rw [BWf]; exact ⟨hl, LWf.mono m12 (fun _ h => h) (fun _ _ => rfl) _ b1, b2⟩
end

/-- **`+split` returns** from a state in `%run` mode where the block of every label is there:
the two halves are `LWf` at the new counter and the block it returns is new and there. -/
theorem splitL_ret {nex : NextL S} {g : Gen Map} (hd : g.drop = false) (hp : ∀ o, Pl o → HasB g o)
    (hw : LWf (SOK g.re) Pl π nex.laz) (hta : nex.th.args = []) (hth : HasB g nex.th.there) :
    Ret (splitL nex : CM Map (Lazy S × Lazy S × Nat)) g fun p g' =>
      Up g g' ∧ LWf (SOK g'.re) Pl π p.1 ∧ LWf (SOK g'.re) Pl π p.2.1 ∧ p.2.2 = g.bo ∧ HasB g' g.bo := by
  unfold splitL
  refine Ret.bind (emit_ret _ hd (blkN_hop hta hth)) fun o g1 h1 => ?_
  obtain ⟨rfl, u1, b1, r1, -⟩ := h1
  refine Ret.bind (splitLoop_ret nex.laz g.bo g1 b1 (fun o h => u1.blocks _ (hp o h))
    (by rw [r1]; exact hw)) fun p g2 h2 => ?_
  obtain ⟨h, t⟩ := p
  exact Ret.pure ⟨u1.trans h2.1, h2.2.1, h2.2.2, rfl, h2.1.blocks _ b1⟩

end Split

/-! ## `+into` -/

theorem intoLok_fold {axe : Nat} (ha : axe ≠ 0) : ∀ (l : List Nat) (d r : S), (∀ y ∈ l, y ≠ 0) →
    (∀ y ∈ HoonSet.toList d, y ≠ 0) → (∀ y ∈ HoonSet.toList r, y ≠ 0) →
    ∃ d' r', l.foldl (intoStep axe) (some (d, r)) = some (d', r') ∧
      (∀ y ∈ HoonSet.toList d', y ≠ 0) ∧ ∀ y ∈ HoonSet.toList r', y ≠ 0
  | [], d, r, _, hd, hr => ⟨d, r, rfl, hd, hr⟩
  | a :: l, d, r, hl, hd, hr => by
    have a0 : a ≠ 0 := hl a List.mem_cons_self
    have hl' : ∀ y ∈ l, y ≠ 0 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons]
    cases e : gep axe a with
    | none => exact absurd (gep_crash.mp e) (by omega)
    | some x =>
      cases x with
      | none =>
        have es : intoStep axe (some (d, r)) a = some (d, HoonSet.put r a) := by simp [intoStep, ha, e]
        rw [es]
        exact intoLok_fold ha l d _ hl' hd (fun y hy => by
          rcases (HoonSet.mem_put _ _ _).mp hy with e' | e'
          · rw [e']; exact a0
          · exact hr y e')
      | some k =>
        by_cases k1 : k = 1
        · have es : intoStep axe (some (d, r)) a = some (d, r) := by simp [intoStep, ha, e, k1]
          rw [es]
          exact intoLok_fold ha l d r hl' hd hr
        · have es : intoStep axe (some (d, r)) a = some (HoonSet.put d k, r) := by simp [intoStep, ha, e, k1]
          rw [es]
          exact intoLok_fold ha l _ r hl' (fun y hy => by
            rcases (HoonSet.mem_put _ _ _).mp hy with e' | e'
            · rw [e']; have := (gep_some e).2.1; omega
            · exact hd y e') hr

/-- The loop of `+into-need` returns where the block is there. -/
theorem intoLoop_ret {o : Nat} : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole)
    (g : Gen Map), HasB g o → Ret (intoLoop o axe ned tack ops : CM Map (Need × Need)) g fun _ g' => Up g g' := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
  intro ned tack ops g hb
  rw [intoLoop]
  by_cases h1 : axe ≤ 1
  · rw [dif_pos h1]
    refine Ret.bind (addOps_ret hb ops) fun _ g1 h => ?_
    exact Ret.pure h.1
  rw [dif_neg h1]
  have lt := mas_lt axe (by omega)
  cases ned with
  | none => exact ih _ lt _ _ _ _ hb
  | this r =>
    simp only
    refine Ret.bind (ret_re g) fun l g1 e1 => ?_
    rw [e1.2]
    refine Ret.bind (ret_re _) fun r' g2 e2 => ?_
    rw [e2.2]
    exact (ih _ lt _ _ _ { { g with re := g.re + 1 } with re := g.re + 1 + 1 } hb).mono fun _ g3 u =>
      ((OnlyRe.succ g).up.trans (OnlyRe.succ _).up).trans u
  | pair p q => simp only; exact ih _ lt _ _ _ _ hb
  | both r hh t =>
    simp only
    refine Ret.bind (must_ret hh g) fun l g1 h1 => ?_
    refine Ret.bind (must_ret t g1) fun r' g2 h2 => ?_
    have u2 : Up g g2 := h1.up.trans h2.up
    exact (ih _ lt _ _ _ g2 (u2.blocks _ hb)).mono fun _ g3 u => u2.trans u

/-- **`+into-sure` returns** at an axis that is not `0` where the block is there and the need
looks at no axis `0`. -/
theorem intoSure_ret {axe : Nat} (ha : axe ≠ 0) {g : Gen Map} {o : Nat} {s : Sure S} (hb : HasB g o)
    (hs : SOK g.re s) :
    Ret (intoSure axe s o : CM Map (Sure S × Sure S)) g fun p g' => Up g g' ∧ SOK g'.re p.1 ∧ SOK g'.re p.2 := by
  obtain ⟨ld, lr, el, hd, hr⟩ := intoLok_fold ha (HoonSet.toList s.lok) (HoonSet.empty : S) HoonSet.empty hs.1
    (fun y hy => absurd hy (HoonSet.mem_empty y)) (fun y hy => absurd hy (HoonSet.mem_empty y))
  have hr' : ∀ y ∈ HoonSet.toList (if axe = 1 then lr else HoonSet.put lr axe), y ≠ 0 := by
    intro y hy
    split at hy
    · exact hr y hy
    · rcases (HoonSet.mem_put _ _ _).mp hy with e | e
      · rw [e]; exact ha
      · exact hr y e
  have key : Ret (intoNeed axe s.ned o : CM Map (Need × Need)) g fun p g' =>
      Up g g' ∧ NB g'.re p.1 ∧ NB g'.re p.2 := by
    unfold intoNeed
    rw [if_neg ha]
    by_cases a1 : axe = 1
    · rw [if_pos a1]; exact Ret.pure ⟨Up.refl g, hs.2, nb_none _⟩
    · rw [if_neg a1]
      refine ((intoLoop_ret axe s.ned [] [] g hb).spec fun x g' e =>
        keeps_intoLoop axe s.ned [] [] g g' x e hs.2 (fun _ he => absurd he List.not_mem_nil)
          (fun _ hq => absurd hq List.not_mem_nil)).mono fun p g' h => ⟨h.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨⟨nd, nr⟩, g', e, u, n1, n2⟩ := key
  refine ⟨(⟨nd, ld⟩, ⟨nr, if axe = 1 then lr else HoonSet.put lr axe⟩), g', ?_, u, ⟨hd, n1⟩, ⟨hr', n2⟩⟩
  unfold intoSure intoLok
  rw [el, Option.bind_some, e]
  rfl

section Into
variable {Pl : Nat → Prop} {π : Nat → Nat} {axe : Nat} (ha : axe ≠ 0)
include ha

mutual
/-- **The loop of `+into` returns** at an axis that is not `0` where its block and the block of
every label are there, with two needs that are `LWf` again. -/
theorem intoLoopL_ret : ∀ (l : Lazy S) (o : Nat) (g : Gen Map), HasB g o → (∀ o, Pl o → HasB g o) →
    LWf (SOK g.re) Pl π l →
    Ret (intoLoopL axe l o) g fun p g' => Up g g' ∧ LWf (SOK g'.re) Pl π p.1 ∧ LWf (SOK g'.re) Pl π p.2
  | mk s f b, o, g, hb, hp, hw => by
    rw [LWf] at hw
    obtain ⟨hs, hf, hbd⟩ := hw
    unfold intoLoopL
    refine Ret.bind (intoSure_ret ha hb hs) fun p g1 h1 => ?_
    obtain ⟨sh, st⟩ := p
    obtain ⟨u1, a1, b1⟩ := h1
    by_cases hfb : (f.isEmpty && b.isEmpty) = true
    · simp only [hfb, ↓reduceIte]
      exact Ret.pure ⟨u1, lwf_ofSure a1, lwf_ofSure b1⟩
    · simp only [hfb, ↓reduceIte]
      have m1 : ∀ s : Sure S, SOK g.re s → SOK g1.re s := fun s h => h.mono u1.re
      refine Ret.bind (intoForks_ret f g1 (fun o h => u1.blocks _ (hp o h))
        (FWf.mono m1 (fun _ h => h) (fun _ _ => rfl) f hf)) fun pf g2 h2 => ?_
      obtain ⟨fh, ft⟩ := pf
      obtain ⟨u2, a2, b2⟩ := h2
      have m2 : ∀ s : Sure S, SOK g.re s → SOK g2.re s := fun s h => h.mono (Nat.le_trans u1.re u2.re)
      refine Ret.bind (intoBonds_ret b g2 (fun o h => u2.blocks _ (u1.blocks _ (hp o h)))
        (BWf.mono m2 (fun _ h => h) (fun _ _ => rfl) b hbd)) fun pb g3 h3 => ?_
      obtain ⟨bh, bt⟩ := pb
      obtain ⟨u3, a3, b3⟩ := h3
      have m3 : ∀ s : Sure S, SOK g2.re s → SOK g3.re s := fun s h => h.mono u3.re
      have m13 : ∀ s : Sure S, SOK g1.re s → SOK g3.re s := fun s h => h.mono (Nat.le_trans u2.re u3.re)
      refine Ret.pure ⟨(u1.trans u2).trans u3, lwf_prune ?_, lwf_prune ?_⟩
      · rw [lwf_mk]; exact ⟨m13 _ a1, FWf.mono m3 (fun _ h => h) (fun _ _ => rfl) _ a2, a3⟩
      · rw [lwf_mk]; exact ⟨m13 _ b1, FWf.mono m3 (fun _ h => h) (fun _ _ => rfl) _ b2, b3⟩

theorem intoForks_ret : ∀ (f : List (ForkE S)) (g : Gen Map), (∀ o, Pl o → HasB g o) →
    FWf (SOK g.re) Pl π f →
    Ret (intoForks axe f) g fun p g' => Up g g' ∧ FWf (SOK g'.re) Pl π p.1 ∧ FWf (SOK g'.re) Pl π p.2
  | [], g, _, _ => by
    unfold intoForks
    exact Ret.pure ⟨Up.refl g, by rw [FWf]; trivial, by rw [FWf]; trivial⟩
  | ((oy, y), (on, n)) :: rest, g, hp, hw => by
    rw [FWf] at hw
    obtain ⟨hl, hy, hn, hr⟩ := hw
    unfold intoForks
    refine Ret.bind (intoLoopL_ret y oy g (hp _ hl.1) hp hy) fun py g1 h1 => ?_
    obtain ⟨yh, yt⟩ := py
    obtain ⟨u1, a1, b1⟩ := h1
    have hp1 : ∀ o, Pl o → HasB g1 o := fun o h => u1.blocks _ (hp o h)
    refine Ret.bind (intoLoopL_ret n on g1 (hp1 _ hl.2.1) hp1
      (LWf.mono (fun s h => h.mono u1.re) (fun _ h => h) (fun _ _ => rfl) n hn)) fun pn g2 h2 => ?_
    obtain ⟨nh, nt⟩ := pn
    obtain ⟨u2, a2, b2⟩ := h2
    have hp2 : ∀ o, Pl o → HasB g2 o := fun o h => u2.blocks _ (hp1 o h)
    refine Ret.bind (intoForks_ret rest g2 hp2
      (FWf.mono (fun s h => h.mono (Nat.le_trans u1.re u2.re)) (fun _ h => h) (fun _ _ => rfl) rest hr))
      fun pr g3 h3 => ?_
    obtain ⟨rh, rt⟩ := pr
    obtain ⟨u3, a3, b3⟩ := h3
    have m13 : ∀ s : Sure S, SOK g1.re s → SOK g3.re s := fun s h => h.mono (Nat.le_trans u2.re u3.re)
    have m23 : ∀ s : Sure S, SOK g2.re s → SOK g3.re s := fun s h => h.mono u3.re
    refine Ret.pure ⟨(u1.trans u2).trans u3, ?_, ?_⟩
    · rw [FWf]
      exact ⟨hl, LWf.mono m13 (fun _ h => h) (fun _ _ => rfl) _ a1, LWf.mono m23 (fun _ h => h) (fun _ _ => rfl) _ a2, a3⟩
    · rw [FWf]
      exact ⟨hl, LWf.mono m13 (fun _ h => h) (fun _ _ => rfl) _ b1, LWf.mono m23 (fun _ h => h) (fun _ _ => rfl) _ b2, b3⟩

theorem intoBonds_ret : ∀ (b : List (Nat × Lazy S)) (g : Gen Map), (∀ o, Pl o → HasB g o) →
    BWf (SOK g.re) Pl π b →
    Ret (intoBonds axe b) g fun p g' => Up g g' ∧ BWf (SOK g'.re) Pl π p.1 ∧ BWf (SOK g'.re) Pl π p.2
  | [], g, _, _ => by
    unfold intoBonds
    exact Ret.pure ⟨Up.refl g, by rw [BWf]; trivial, by rw [BWf]; trivial⟩
  | (o, l) :: rest, g, hp, hw => by
    rw [BWf] at hw
    obtain ⟨hl, hy, hr⟩ := hw
    unfold intoBonds
    refine Ret.bind (intoLoopL_ret l o g (hp _ hl) hp hy) fun pl g1 h1 => ?_
    obtain ⟨lh, lt⟩ := pl
    obtain ⟨u1, a1, b1⟩ := h1
    have hp1 : ∀ o, Pl o → HasB g1 o := fun o h => u1.blocks _ (hp o h)
    refine Ret.bind (intoBonds_ret rest g1 hp1
      (BWf.mono (fun s h => h.mono u1.re) (fun _ h => h) (fun _ _ => rfl) rest hr)) fun pr g2 h2 => ?_
    obtain ⟨rh, rt⟩ := pr
    obtain ⟨u2, a2, b2⟩ := h2
    have m12 : ∀ s : Sure S, SOK g1.re s → SOK g2.re s := fun s h => h.mono u2.re
    refine Ret.pure ⟨u1.trans u2, ?_, ?_⟩
    · rw [BWf]; exact ⟨hl, LWf.mono m12 (fun _ h => h) (fun _ _ => rfl) _ a1, a2⟩
    · rw [BWf]; exact ⟨hl, LWf.mono m12 (fun _ h => h) (fun _ _ => rfl) _ b1, b2⟩
end

/-- **`+into` returns** at an axis that is not `0`, from a state in `%run` mode where the block
of every label is there. -/
theorem intoL_ret {nex : NextL S} {g : Gen Map} (hd : g.drop = false) (hp : ∀ o, Pl o → HasB g o)
    (hw : LWf (SOK g.re) Pl π nex.laz) (hta : nex.th.args = []) (hth : HasB g nex.th.there) :
    Ret (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) g fun p g' =>
      Up g g' ∧ LWf (SOK g'.re) Pl π p.1 ∧ LWf (SOK g'.re) Pl π p.2.1 ∧ p.2.2 = g.bo ∧ HasB g' g.bo := by
  unfold intoL
  refine Ret.bind (emit_ret _ hd (blkN_hop hta hth)) fun o g1 h1 => ?_
  obtain ⟨rfl, u1, b1, r1, -⟩ := h1
  refine Ret.bind (intoLoopL_ret ha nex.laz g.bo g1 b1 (fun o h => u1.blocks _ (hp o h))
    (by rw [r1]; exact hw)) fun p g2 h2 => ?_
  obtain ⟨h, t⟩ := p
  exact Ret.pure ⟨u1.trans h2.1, h2.2.1, h2.2.2, rfl, h2.1.blocks _ b1⟩

end Into

/-! ## `+copy` -/

/-- `+copy-need-make-ops` returns; only `re` grows. -/
theorem copyNeed_ret : ∀ (a b : Need) (ops : List Pole) (g : Gen Map),
    Ret (copyNeed a b ops : CM Map (Need × List Pole)) g fun _ g' => OnlyRe g g' := by
  intro a
  induction a with
  | none => intro b ops g; unfold copyNeed; exact Ret.pure (OnlyRe.refl g)
  | this rl =>
    intro b ops g
    cases b with
    | none => unfold copyNeed; exact Ret.pure (OnlyRe.refl g)
    | this rr => unfold copyNeed; exact Ret.pure (OnlyRe.refl g)
    | both x h t => unfold copyNeed; exact Ret.pure (OnlyRe.refl g)
    | pair p q => unfold copyNeed; exact ⟨_, _, rfl, OnlyRe.succ g⟩
  | pair pl ql ihp ihq =>
    intro b ops g
    cases b with
    | none => unfold copyNeed; exact Ret.pure (OnlyRe.refl g)
    | this rr => unfold copyNeed; exact ⟨_, _, rfl, OnlyRe.succ g⟩
    | pair pr qr =>
      unfold copyNeed
      refine Ret.bind (ihp pr ops g) fun x g1 h1 => ?_
      refine Ret.bind (ihq qr x.2 g1) fun y g2 h2 => ?_
      exact Ret.pure (h1.trans h2)
    | both x h t =>
      unfold copyNeed
      refine Ret.bind (ihp h ops g) fun x g1 h1 => ?_
      refine Ret.bind (ihq t x.2 g1) fun y g2 h2 => ?_
      exact Ret.pure (h1.trans h2)
  | both rl hl tl ihh iht =>
    intro b ops g
    cases b with
    | none => unfold copyNeed; exact Ret.pure (OnlyRe.refl g)
    | this rr => unfold copyNeed; exact Ret.pure (OnlyRe.refl g)
    | both x hr tr =>
      unfold copyNeed
      refine Ret.bind (ihh hr _ g) fun x g1 h1 => ?_
      refine Ret.bind (iht tr x.2 g1) fun y g2 h2 => ?_
      exact Ret.pure (h1.trans h2)
    | pair p q =>
      unfold copyNeed
      refine Ret.bind (ret_re g) fun x g0 e => ?_
      rw [e.2]
      refine Ret.bind (ihh p _ _) fun x g1 h1 => ?_
      refine Ret.bind (iht q x.2 g1) fun y g2 h2 => ?_
      exact Ret.pure (((OnlyRe.succ g).trans h1).trans h2)

theorem get_foldl_put_some {α : Type} (key : α → Nat) (k : Nat) : ∀ (l : List α) (m : Map α) (e : α),
    HoonMap.get (l.foldl (fun m e => HoonMap.put m (key e) e) m) k = some e →
      (e ∈ l ∧ key e = k) ∨ HoonMap.get m k = some e
  | [], m, e, h => Or.inr h
  | a :: l, m, e, h => by
    rcases get_foldl_put_some key k l _ e h with h1 | h1
    · exact Or.inl ⟨List.mem_cons_of_mem _ h1.1, h1.2⟩
    · rw [HoonMap.get_put] at h1
      split at h1
      · rename_i hk
        cases h1
        exact Or.inl ⟨List.mem_cons_self, hk.symm⟩
      · exact Or.inr h1

/-- **What `index` finds is an entry of the list, under its own key.** -/
theorem index_get {α : Type} (key : α → Nat) {l : List α} {k : Nat} {e : α}
    (h : HoonMap.get (index (Map := Map) key l) k = some e) : e ∈ l ∧ key e = k := by
  rcases get_foldl_put_some key k l _ e h with h1 | h1
  · exact h1
  · rw [HoonMap.get_empty] at h1; cases h1

section Copy
variable {Pl : Nat → Prop} {π : Nat → Nat}

mutual
/-- **`+copy-lazy` returns** where its block and the block of every label are there and both
needs are `LWf` with ONE `π`: two forks at one yes label have one no label, so the assert of the
merge does not fire. -/
theorem copyLazyL_ret : ∀ (a b : Lazy S) (o : Nat) (g : Gen Map), HasB g o → (∀ o, Pl o → HasB g o) →
    LWf (SOK g.re) Pl π a → LWf (SOK g.re) Pl π b →
    Ret (copyLazyL (Map := Map) o a b) g fun r g' => Up g g' ∧ LWf (SOK g'.re) Pl π r
  | mk s1 f1 b1, second, o, g, hb, hp, ha, hsec => by
    rw [LWf] at ha
    obtain ⟨hs1, hf1, hb1⟩ := ha
    obtain ⟨hs2, hf2, hb2⟩ := (lwf_iff second).mp hsec
    unfold copyLazyL
    refine Ret.bind ((copyNeed_ret s1.ned second.sure.ned [] g).spec fun x g' e =>
      keeps_copyNeed e hs1.2 hs2.2) fun p g1 h1 => ?_
    obtain ⟨ned, ops⟩ := p
    obtain ⟨o1, -, n1, -⟩ := h1
    have u1 : Up g g1 := o1.up
    refine Ret.bind (addOps_ret (u1.blocks _ hb) ops) fun _ g2 h2 => ?_
    obtain ⟨u2, r2⟩ := h2
    have u02 : Up g g2 := u1.trans u2
    have hp2 : ∀ o, Pl o → HasB g2 o := fun o h => u02.blocks _ (hp o h)
    have m2 : ∀ s : Sure S, SOK g.re s → SOK g2.re s := fun s h => h.mono u02.re
    have hf1' := FWf.mono m2 (fun _ h => h) (fun _ _ => rfl) f1 hf1
    have hf2' := FWf.mono m2 (fun _ h => h) (fun _ _ => rfl) second.fork hf2
    refine Ret.bind (Q := fun fk g3 => Up g2 g3 ∧ FWf (SOK g3.re) Pl π fk) ?fk fun fork g3 h3 => ?cont1
    case fk =>
      by_cases e2 : second.fork.isEmpty = true
      · simp only [e2, ↓reduceIte]; exact Ret.pure ⟨Up.refl _, hf1'⟩
      · by_cases e1 : f1.isEmpty = true
        · simp only [e2, e1, ↓reduceIte]; exact Ret.pure ⟨Up.refl _, hf2'⟩
        · simp only [e2, e1, ↓reduceIte]
          refine Ret.bind (mergeForks_ret (index (Map := Map) (fun e : ForkE S => e.1.1) second.fork) f1 g2 hp2
            (fun k e he => ⟨(index_get _ he).2, (fwf_iff _).mp hf2' e (index_get _ he).1⟩) hf1') fun m g3 h3 => ?_
          refine Ret.pure ⟨h3.1, (fwf_iff _).mpr fun e he => ?_⟩
          rcases List.mem_append.mp he with he | he
          · exact (fwf_iff _).mp h3.2 e he
          · have := (fwf_iff _).mp hf2' e (List.mem_filter.mp he).1
            exact ⟨this.1, LWf.mono (fun s h => h.mono h3.1.re) (fun _ h => h) (fun _ _ => rfl) _ this.2.1,
              LWf.mono (fun s h => h.mono h3.1.re) (fun _ h => h) (fun _ _ => rfl) _ this.2.2⟩
    obtain ⟨u3, w3⟩ := h3
    have u03 : Up g g3 := u02.trans u3
    have hp3 : ∀ o, Pl o → HasB g3 o := fun o h => u03.blocks _ (hp o h)
    have m3 : ∀ s : Sure S, SOK g.re s → SOK g3.re s := fun s h => h.mono u03.re
    have hb1' := BWf.mono m3 (fun _ h => h) (fun _ _ => rfl) b1 hb1
    have hb2' := BWf.mono m3 (fun _ h => h) (fun _ _ => rfl) second.bond hb2
    refine Ret.bind (Q := fun bd g4 => Up g3 g4 ∧ BWf (SOK g4.re) Pl π bd) ?bd fun bond g4 h4 => ?fin
    case bd =>
      by_cases e2 : second.bond.isEmpty = true
      · simp only [e2, ↓reduceIte]; exact Ret.pure ⟨Up.refl _, hb1'⟩
      · by_cases e1 : b1.isEmpty = true
        · simp only [e2, e1, ↓reduceIte]; exact Ret.pure ⟨Up.refl _, hb2'⟩
        · simp only [e2, e1, ↓reduceIte]
          refine Ret.bind (mergeBonds_ret (index (Map := Map) (fun e : Nat × Lazy S => e.1) second.bond) b1 g3 hp3
            (fun k e he => ⟨(index_get _ he).2, (bwf_iff _).mp hb2' e (index_get _ he).1⟩) hb1') fun m g4 h4 => ?_
          refine Ret.pure ⟨h4.1, (bwf_iff _).mpr fun e he => ?_⟩
          rcases List.mem_append.mp he with he | he
          · exact (bwf_iff _).mp h4.2 e he
          · have := (bwf_iff _).mp hb2' e (List.mem_filter.mp he).1
            exact ⟨this.1, LWf.mono (fun s h => h.mono h4.1.re) (fun _ h => h) (fun _ _ => rfl) _ this.2⟩
    obtain ⟨u4, w4⟩ := h4
    refine Ret.pure ⟨u03.trans u4, (lwf_mk _ _ _).mpr ⟨⟨fun y hy => ?_, n1.mono ?_⟩,
      FWf.mono (fun s h => h.mono u4.re) (fun _ h => h) (fun _ _ => rfl) _ w3, w4⟩⟩
    · rcases (HoonSet.mem_uni _ _ _).mp hy with h | h
      · exact hs1.1 y h
      · exact hs2.1 y h
    · exact Nat.le_trans u2.re (Nat.le_trans u3.re u4.re)

theorem mergeForks_ret (idx : Map (ForkE S)) : ∀ (l : List (ForkE S)) (g : Gen Map), (∀ o, Pl o → HasB g o) →
    (∀ k e, HoonMap.get idx k = some e → e.1.1 = k ∧ FOK (SOK g.re) Pl π e) → FWf (SOK g.re) Pl π l →
    Ret (mergeForks idx l) g fun r g' => Up g g' ∧ FWf (SOK g'.re) Pl π r
  | [], g, _, _, _ => by unfold mergeForks; exact Ret.pure ⟨Up.refl g, by rw [FWf]; trivial⟩
  | ((oy, y), (on, n)) :: rest, g, hp, hi, hw => by
    rw [FWf] at hw
    obtain ⟨hl, hy, hn, hr⟩ := hw
    unfold mergeForks
    refine Ret.bind (Q := fun e g1 => Up g g1 ∧ FOK (SOK g1.re) Pl π e) ?elF fun e g1 h1 => ?contF
    case elF =>
      split
      · exact Ret.pure ⟨Up.refl g, hl, hy, hn⟩
      · rename_i k my mon mn heq
        obtain ⟨hk, hfo⟩ := hi _ _ heq
        simp only at hk hfo
        have hmon : on = mon := by rw [hl.2.2, ← hk]; exact hfo.1.2.2.symm
        rw [if_pos hmon]
        refine Ret.bind (copyLazyL_ret y my oy g (hp _ hl.1) hp hy hfo.2.1) fun y' g1 h1 => ?_
        have hp1 : ∀ o, Pl o → HasB g1 o := fun o h => h1.1.blocks _ (hp o h)
        have m1 : ∀ s : Sure S, SOK g.re s → SOK g1.re s := fun s h => h.mono h1.1.re
        refine Ret.bind (copyLazyL_ret n mn on g1 (hp1 _ hl.2.1) hp1
          (LWf.mono m1 (fun _ h => h) (fun _ _ => rfl) n hn)
          (LWf.mono m1 (fun _ h => h) (fun _ _ => rfl) mn hfo.2.2)) fun n' g2 h2 => ?_
        exact Ret.pure ⟨h1.1.trans h2.1, hl,
          LWf.mono (fun s h => h.mono h2.1.re) (fun _ h => h) (fun _ _ => rfl) _ h1.2, h2.2⟩
    obtain ⟨u1, w1⟩ := h1
    have m1 : ∀ s : Sure S, SOK g.re s → SOK g1.re s := fun s h => h.mono u1.re
    refine Ret.bind (mergeForks_ret idx rest g1 (fun o h => u1.blocks _ (hp o h))
      (fun k e he => ⟨(hi k e he).1, (hi k e he).2.1,
        LWf.mono m1 (fun _ h => h) (fun _ _ => rfl) _ (hi k e he).2.2.1,
        LWf.mono m1 (fun _ h => h) (fun _ _ => rfl) _ (hi k e he).2.2.2⟩)
      (FWf.mono m1 (fun _ h => h) (fun _ _ => rfl) rest hr)) fun r g2 h2 => ?_
    refine Ret.pure ⟨u1.trans h2.1, (fwf_iff _).mpr fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨w1.1, LWf.mono (fun s h => h.mono h2.1.re) (fun _ h => h) (fun _ _ => rfl) _ w1.2.1,
        LWf.mono (fun s h => h.mono h2.1.re) (fun _ h => h) (fun _ _ => rfl) _ w1.2.2⟩
    · exact (fwf_iff _).mp h2.2 x hx

theorem mergeBonds_ret (idx : Map (Nat × Lazy S)) : ∀ (l : List (Nat × Lazy S)) (g : Gen Map),
    (∀ o, Pl o → HasB g o) →
    (∀ k e, HoonMap.get idx k = some e → e.1 = k ∧ Pl e.1 ∧ LWf (SOK g.re) Pl π e.2) → BWf (SOK g.re) Pl π l →
    Ret (mergeBonds idx l) g fun r g' => Up g g' ∧ BWf (SOK g'.re) Pl π r
  | [], g, _, _, _ => by unfold mergeBonds; exact Ret.pure ⟨Up.refl g, by rw [BWf]; trivial⟩
  | (ob, l) :: rest, g, hp, hi, hw => by
    rw [BWf] at hw
    obtain ⟨hl, hy, hr⟩ := hw
    unfold mergeBonds
    refine Ret.bind (Q := fun e g1 => Up g g1 ∧ Pl e.1 ∧ LWf (SOK g1.re) Pl π e.2) ?elB fun e g1 h1 => ?contB
    case elB =>
      split
      · exact Ret.pure ⟨Up.refl g, hl, hy⟩
      · rename_i k m heq
        obtain ⟨-, -, hm⟩ := hi _ _ heq
        refine Ret.bind (copyLazyL_ret l m ob g (hp _ hl) hp hy hm) fun l' g1 h1 => ?_
        exact Ret.pure ⟨h1.1, hl, h1.2⟩
    obtain ⟨u1, w1⟩ := h1
    have m1 : ∀ s : Sure S, SOK g.re s → SOK g1.re s := fun s h => h.mono u1.re
    refine Ret.bind (mergeBonds_ret idx rest g1 (fun o h => u1.blocks _ (hp o h))
      (fun k e he => ⟨(hi k e he).1, (hi k e he).2.1, LWf.mono m1 (fun _ h => h) (fun _ _ => rfl) _ (hi k e he).2.2⟩)
      (BWf.mono m1 (fun _ h => h) (fun _ _ => rfl) rest hr)) fun r g2 h2 => ?_
    refine Ret.pure ⟨u1.trans h2.1, (bwf_iff _).mpr fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨w1.1, LWf.mono (fun s h => h.mono h2.1.re) (fun _ h => h) (fun _ _ => rfl) _ w1.2⟩
    · exact (bwf_iff _).mp h2.2 x hx
end

/-- **`+copy` returns** from a state in `%run` mode where the block of every label is there and
both needs are `LWf` with one `π`: its need is `LWf` at the new counter, its block new and
there. -/
theorem copyL_ret {first : NextL S} {second : Lazy S} {g : Gen Map} (hd : g.drop = false)
    (hp : ∀ o, Pl o → HasB g o) (h1 : LWf (SOK g.re) Pl π first.laz) (h2 : LWf (SOK g.re) Pl π second)
    (hta : first.th.args = []) (hth : HasB g first.th.there) :
    Ret (copyL first second : CM Map (NextL S)) g fun nex g' =>
      Up g g' ∧ LWf (SOK g'.re) Pl π nex.laz ∧ nex.th = jmp0 g.bo ∧ HasB g' g.bo := by
  unfold copyL
  refine Ret.bind (emit_ret _ hd (blkN_hop hta hth)) fun o g1 e1 => ?_
  obtain ⟨rfl, u1, b1, r1, -⟩ := e1
  refine Ret.bind (copyLazyL_ret first.laz second g.bo g1 b1 (fun o h => u1.blocks _ (hp o h))
    (by rw [r1]; exact h1) (by rw [r1]; exact h2)) fun laz g2 h => ?_
  exact Ret.pure ⟨u1.trans h.1, h.2, rfl, h.1.blocks _ b1⟩

end Copy

/-! ## `+from` -/

/-- `+from-sure` at an axis of at least `2` keeps `SOK`. -/
theorem fromSure_sok {axe k : Nat} (h : 2 ≤ axe) {s s' : Sure S} (hs : SOK k s) (e : fromSure axe s = some s') :
    SOK k s' := by
  refine ⟨fun y hy => ?_, nb_fromSure e hs.2⟩
  have h0 : axe ≠ 0 := by omega
  have h1 : axe ≠ 1 := by omega
  have peg : ∀ x ∈ HoonSet.toList s.lok, Hoon.pegF axe x ≠ 0 := fun x hx => by
    have := Hoon.pegF_pos axe (by omega) x (by have := hs.1 x hx; omega); omega
  unfold fromSure at e
  simp only [h0, h1, if_false] at e
  split at e
  · cases e
    simp only at hy
    split at hy
    · rw [(mem_setOne _ _).mp hy]; exact h0
    · obtain ⟨x, hx, rfl⟩ := (mem_setRun _ _ _).mp hy; exact peg x hx
  · cases e
    obtain ⟨x, hx, rfl⟩ := (mem_setRun _ _ _).mp hy; exact peg x hx

section From
variable {Pl : Nat → Prop} {π : Nat → Nat} {axe k : Nat} (h : 2 ≤ axe)
include h

mutual
/-- **`+from` at an axis of at least `2` returns an `LWf` need** (the same labels, the same
`π`). -/
theorem fromL_wf : ∀ l : Lazy S, LWf (SOK k) Pl π l → ∃ l', fromL axe l = some l' ∧ LWf (SOK k) Pl π l'
  | mk s f b, hw => by
    rw [LWf] at hw
    obtain ⟨s', hs⟩ := fromSure_some h s
    obtain ⟨f', hf, wf⟩ := fromForks_wf f hw.2.1
    obtain ⟨b', hb, wb⟩ := fromBonds_wf b hw.2.2
    have ws := fromSure_sok h hw.1 hs
    unfold fromL
    split
    · exact ⟨_, by rw [hs]; rfl, lwf_ofSure ws⟩
    · exact ⟨_, by rw [hs, hf, hb]; rfl, (lwf_mk _ _ _).mpr ⟨ws, wf, wb⟩⟩

theorem fromForks_wf : ∀ f : List (ForkE S), FWf (SOK k) Pl π f →
    ∃ f', fromForks axe f = some f' ∧ FWf (SOK k) Pl π f'
  | [], _ => ⟨[], by unfold fromForks; rfl, by rw [FWf]; trivial⟩
  | ((oy, y), (on, n)) :: rest, hw => by
    rw [FWf] at hw
    obtain ⟨y', hy, wy⟩ := fromL_wf y hw.2.1
    obtain ⟨n', hn, wn⟩ := fromL_wf n hw.2.2.1
    obtain ⟨r, hr, wr⟩ := fromForks_wf rest hw.2.2.2
    exact ⟨_, by unfold fromForks; rw [hy, hn, hr]; rfl, by rw [FWf]; exact ⟨hw.1, wy, wn, wr⟩⟩

theorem fromBonds_wf : ∀ b : List (Nat × Lazy S), BWf (SOK k) Pl π b →
    ∃ b', fromBonds axe b = some b' ∧ BWf (SOK k) Pl π b'
  | [], _ => ⟨[], by unfold fromBonds; rfl, by rw [BWf]; trivial⟩
  | (o, l) :: rest, hw => by
    rw [BWf] at hw
    obtain ⟨l', hl, wl⟩ := fromL_wf l hw.2.1
    obtain ⟨r, hr, wr⟩ := fromBonds_wf rest hw.2.2
    exact ⟨_, by unfold fromBonds; rw [hl, hr]; rfl, by rw [BWf]; exact ⟨hw.1, wl, wr⟩⟩
end

end From

end Comp
end SkaModel
end Formalization
