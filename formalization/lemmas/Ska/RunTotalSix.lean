import lemmas.Ska.RunTotalLeap
import lemmas.Ska.RunTotalReach

/-!
# The run returns: `%6` under `%next` (phases S and F; track T, README Gaps 34)

The arms the case `%6` under a goal `%next` has and no other case: `+fork` (`+fork-sure`,
`+fork-need`, the loop over forks and bonds with `+copy-tag`, `+proxy`, `+insert-hop`) and `+sect`
with its thread.  Each returns, as a step of `Up`:

* `Up.put`: one block replaced, by one with no parameter that ends in a `%hop` where it was a
  tagged one of that shape, and by one that hops to the same block where it was untagged.
* `oo_ret`, `emir_ret` (a label with no block yet), `copyTag_ret` (two labels with no block yet),
  `insertHop_ret` (a tagged block with no parameter that ends in a `%hop`; the body goes to a
  label with no block yet), `forkNeedGo_ret`, `forkNeed_ret`, `forkSure_ret`.
* `sectStep_ret`, `sectFold_ret`, `jabBlock_ret`, **`sectThread_ret`**: the thread of `+sect`
  returns when the two ends hop to one block, which is there and has no tag.
* **`sect_ret`**: `+sect` returns the fork of the two branches' needs at two new labels.
* **`sixSimpleT`**: phase S (`SixSimpleT`).
* Since T4: every step here keeps the block graph `BG` (`Up.put` takes its step; `BG.put_args`,
  `sectFold_grow` for the thread of `+sect`), and **`toStraight_of_run`**: `+to-straight` returns
  on what `+kerf` leaves of a run's result, from `BG`, the presence of every jump's block and the
  ending chains of passed blocks.
* Since T5: `Up` keeps the complete graph `GX` (`RunTotal.lean`).  `+oo` does not, so `oo_ret`,
  `emir_ret`, `copyTag_ret`, `insertHop_ret`, `forkNeed_ret`, `forkSure_ret` and the mutual
  `forkLoop_ret` / `forkForks_ret` / `forkBonds_ret` are on `Up g g' NoG`, with conjuncts: the
  labels they make and `o0`, `o1` have blocks at the end; under `BG g` and `ChainsEnd g.blocks`
  (and no passed block hopping to `o0`, `o1`) the chains still end, and no label made before but
  the join's target `o` gets a passed block hopping to it.  `insertHop_ret` asks that `o1` does not
  end in a `%hop` and gives `ChainsEnd` when the old target of `a` does not reach `o2`
  (`rch_frame`: it stays among the labels made before the six, or stops at a `%brz`).  `forkL_ret`
  and `sixSimpleT` put the pieces together (`Up.cond`): **the whole `+fork` is a step of `Up`**.
  `gx_put`, `gx_gen0`.
* Track W15: `NoInto g x` (no block leads to `x`; in `RunTotal.lean` since the merge with L1), `StraightAt g o` (what `+to-straight` asks of a
  state at the entry `o`: `BG`, every jump's block there, the chains end, the entry there, `NoInto`),
  `StraightAt.of_gx`, **`toStraightF_at`** (`+to-straight` answers at every need); `toStraight_of_run`
  is generalized in place over the need and goes through `toStraightF_at`.
* Track W19: the thread of `+sect` writes the join's parameters and the ends' arguments, three
  blocks its own `%6` made (the ends `o-0`, `o-1`; the join `+fork-need`'s `barg`, `g.bo ≤ t` in
  `forkLoop_ret` / `forkL_ret`).  So `sectThread_ret`, `sect_ret` and `branchesT` take the `%6`'s
  start `g0` and give the growth from it, each write a step `Up.putSince` (`Up.step` at `k := g0.bo`),
  never a growth of the state after the branches, whose old blocks the thread rewrites.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## One block written -/

theorem nob_get {g : Gen Map} {o : Nat} (h : ¬ HasB g o) : HoonMap.get g.blocks o = Option.none := by
  unfold HasB at h
  cases e : HoonMap.get g.blocks o with
  | none => rfl
  | some b => rw [e] at h; exact absurd rfl h

/-- A block that is there stays there when one block is written. -/
theorem hasB_put {g : Gen Map} {o o' : Nat} {b' : Blob} (h : HasB g o') :
    HasB { g with blocks := HoonMap.put g.blocks o b' } o' := by
  unfold HasB at h ⊢
  simp only [HoonMap.get_put]
  split
  · rfl
  · exact h

/-- **One block written keeps `Into`** where every target of the old block's end is led to after
(track W27). -/
theorem into_put {g : Gen Map} {o : Nat} {b' : Blob}
    (h : ∀ b, HoonMap.get g.blocks o = some b → ∀ j ∈ finTs b.fin, Into { g with blocks := HoonMap.put g.blocks o b' } j.there) :
    ∀ x, Into g x → Into { g with blocks := HoonMap.put g.blocks o b' } x := fun x ⟨k, b, hk, e, j, hj, hx⟩ => by
  by_cases ek : k = o
  · subst ek; exact hx ▸ h b e j hj
  · exact ⟨k, b, hk, by simp only [HoonMap.get_put, if_neg ek]; exact e, j, hj, hx⟩

/-- **The new block at a made label leads where the old one did** (track W27: `+sect` writes the
join's parameters and the ends' arguments, the targets stay). -/
theorem into_put_same {g : Gen Map} {o : Nat} {b' : Blob} (lo : o < g.bo)
    (h : ∀ b, HoonMap.get g.blocks o = some b → ∀ j ∈ finTs b.fin, ∃ j' ∈ finTs b'.fin, j'.there = j.there) :
    ∀ x, Into g x → Into { g with blocks := HoonMap.put g.blocks o b' } x :=
  into_put fun b e j hj => by
    obtain ⟨j', hj', ht⟩ := h b e j hj
    exact ⟨o, b', lo, by simp only [HoonMap.get_put, if_true], j', hj', ht⟩

/-- At a label with no block, a written block keeps `Into`. -/
theorem into_put_hole {g : Gen Map} {o : Nat} {b' : Blob} (hn : ¬ HasB g o) :
    ∀ x, Into g x → Into { g with blocks := HoonMap.put g.blocks o b' } x :=
  into_put fun b e => absurd (show HasB g o by unfold HasB; rw [e]; rfl) hn

/-- (track W28) The blocks of a state with one block written: the old ones, or the written one. -/
theorem argC_put {g : Gen Map} {o : Nat} {b' : Blob}
    (h : ∀ j ∈ finJumps b'.fin, ∀ r, some r ∈ j.args → r < g.re) :
    ∀ y c, HoonMap.get (HoonMap.put g.blocks o b') y = some c →
      (∃ b, HoonMap.get g.blocks y = some b ∧ c.fin = b.fin) ∨
        ∀ j ∈ finJumps c.fin, ∀ r, some r ∈ j.args → r < ({ g with blocks := HoonMap.put g.blocks o b' } : Gen Map).re :=
  fun y c e => by
    simp only [HoonMap.get_put] at e
    split at e
    · cases e; exact Or.inr h
    · exact Or.inl ⟨c, e, rfl⟩

/-- **One block written keeps reach** (track W28c) where every jump of the old block is reached from
its label in the new state, through blocks made since any bound at most the label. -/
theorem reachK_put {g : Gen Map} {o : Nat} {b' : Blob}
    (h : ∀ b, HoonMap.get g.blocks o = some b → ∀ j ∈ finJumps b.fin, ∀ L, L ≤ o →
      RSince { g with blocks := HoonMap.put g.blocks o b' } L o j.there) :
    ReachK g { g with blocks := HoonMap.put g.blocks o b' } := fun L _ _ hp =>
  RSince.lift (fun x b hL hx hb j hj => by
    by_cases e : x = o
    · subst e; exact h b hb j hj L hL
    · exact RSince.step hL hx (by simp only [HoonMap.get_put, if_neg e]; exact hb) hj (RSince.refl _)) hp

/-- At a label with no block, a written block keeps reach. -/
theorem reachK_put_hole {g : Gen Map} {o : Nat} {b' : Blob} (hn : ¬ HasB g o) :
    ReachK g { g with blocks := HoonMap.put g.blocks o b' } :=
  reachK_put fun b e => absurd (show HasB g o by unfold HasB; rw [e]; rfl) hn

/-- A written block at a made label that keeps the targets of the old one keeps reach. -/
theorem reachK_put_same {g : Gen Map} {o : Nat} {b' : Blob} (lo : o < g.bo)
    (h : ∀ b, HoonMap.get g.blocks o = some b → ∀ j ∈ finJumps b.fin, ∃ j' ∈ finJumps b'.fin, j'.there = j.there) :
    ReachK g { g with blocks := HoonMap.put g.blocks o b' } :=
  reachK_put fun b e j hj L hL => by
    obtain ⟨j', m', t'⟩ := h b e j hj
    exact t' ▸ RSince.step hL lo (by simp only [HoonMap.get_put, if_true]) m' (RSince.refl _)

/-- **One block written keeps hole-free reach** (track W28e) where the new block jumps only where the
old one did, or the label had no block. -/
theorem oldF_put {g : Gen Map} {o : Nat} {b' : Blob}
    (h : ∀ b, HoonMap.get g.blocks o = some b → ∀ j' ∈ finJumps b'.fin, ∃ j ∈ finJumps b.fin, j.there = j'.there) :
    OldF g { g with blocks := HoonMap.put g.blocks o b' } :=
  OldF.of_tgt (Nat.le_refl _) fun x b _ e => by
    by_cases ex : x = o
    · subst ex; exact ⟨b', by simp only [HoonMap.get_put, if_true], h b e⟩
    · exact ⟨b, by simp only [HoonMap.get_put, if_neg ex]; exact e, fun j hj => ⟨j, hj, rfl⟩⟩

/-- At a label with no block, a written block keeps hole-free reach. -/
theorem oldF_put_hole {g : Gen Map} {o : Nat} {b' : Blob} (hn : ¬ HasB g o) :
    OldF g { g with blocks := HoonMap.put g.blocks o b' } :=
  oldF_put fun b e => absurd (show HasB g o by unfold HasB; rw [e]; rfl) hn

/-- **One block written**, at a made label: where a tagged block with no parameter that ends in a
`%hop` was, the new one is so; where an untagged block hopped, the new one hops; where a block that
does not end in a `%hop` was, the new one does not; a new passed block there hops as the old one or
to a block that does not end in a `%hop`. -/
theorem Up.put {P : Gen Map → Prop} {g : Gen Map} {o : Nat} {b' : Blob} (lo : o < g.bo)
    (hfr : ¬ HasT g o → ∀ b, HoonMap.get g.blocks o = some b →
      b'.par = b.par ∧ b'.fin = b.fin ∧ ∃ ops, b'.body = ops ++ b.body)
    (hh : HasT g o → HopB g o → b'.par = [] ∧ ∃ t, b'.fin = Termin.hop t)
    (hs : ¬ HasT g o → ∀ t, HopTo g o t → ∃ j, b'.fin = Termin.hop j ∧ j.there = t)
    (hnh : NotHop g.blocks o → ∀ t, b'.fin ≠ Termin.hop t)
    (hby : HasB g o → ∀ y, Byp (HoonMap.put g.blocks o b') o y →
      Byp g.blocks o y ∨ (y < g.bo ∧ NotHop (HoonMap.put g.blocks o b') y))
    (hg : BG g → BG { g with blocks := HoonMap.put g.blocks o b' })
    (hx : BG g → P g → P { g with blocks := HoonMap.put g.blocks o b' })
    (hin : ∀ x, Into g x → Into { g with blocks := HoonMap.put g.blocks o b' } x)
    (harg : ArgC g → ∀ j ∈ finJumps b'.fin, ∀ r, some r ∈ j.args → r < g.re)
    (hrk : ReachK g { g with blocks := HoonMap.put g.blocks o b' })
    (hof : (∃ g0, P g0) → BG g → OldF g { g with blocks := HoonMap.put g.blocks o b' }) :
    Up g { g with blocks := HoonMap.put g.blocks o b' } P := by
  refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun o' h => hasB_put h, fun _ h => h, fun o' h => ?_, fun _ h => Or.inl h,
    fun o' _ ht hb => ?_, fun o' _ ht t hb => ?_, fun o' _ h => ?_, fun x y _ hb hy => ?_, hg, hx,
    fun x b _ ht e => ?_, hin, fun h => h.step (Nat.le_refl _) (argC_put (harg h)) (CondUp.of_eq rfl), hrk, hof⟩
  · unfold HasB at h ⊢
    simp only [HoonMap.get_put] at h
    split at h
    · rename_i e; exact Or.inr (by rw [e]; exact lo)
    · exact Or.inl h
  · by_cases e : o' = o
    · subst e
      obtain ⟨hp, t, hf⟩ := hh ht hb
      exact ⟨b', by simp only [HoonMap.get_put, if_true], hp, t, hf⟩
    · obtain ⟨b, eb, rest⟩ := hb
      exact ⟨b, by simp only [HoonMap.get_put, if_neg e]; exact eb, rest⟩
  · by_cases e : o' = o
    · subst e
      obtain ⟨j, hf, hj⟩ := hs ht t hb
      exact ⟨b', by simp only [HoonMap.get_put, if_true], j, hf, hj⟩
    · obtain ⟨b, eb, rest⟩ := hb
      exact ⟨b, by simp only [HoonMap.get_put, if_neg e]; exact eb, rest⟩
  · by_cases e : o' = o
    · subst e
      exact ⟨b', by simp only [HoonMap.get_put, if_true], hnh h⟩
    · exact notHop_congr (by simp only [HoonMap.get_put, if_neg e]) h
  · by_cases e : x = o
    · subst e
      exact hby hb y hy
    · exact Or.inl (byp_congr (by simp only [HoonMap.get_put, if_neg e]) hy)
  · by_cases ex : x = o
    · subst ex
      obtain ⟨p, f, ops, n⟩ := hfr ht b e
      exact ⟨b', ops, by simp only [HoonMap.get_put, if_true], p, f, n⟩
    · exact ⟨b, [], by simp only [HoonMap.get_put, if_neg ex]; exact e, rfl, rfl, rfl⟩

/-- **One block written at a label made since `g0`** (track W19: the thread of `+sect` writes only
the blocks its own `%6` made, so it is composed from the `%6`'s start): the growth from `g0` goes on
when the block keeps not ending in a `%hop` where it did not, and the graph and the condition stay. -/
theorem Up.putSince {P : Gen Map → Prop} {g0 g : Gen Map} (u : Up g0 g P) {o : Nat} {b' : Blob} (hk : g0.bo ≤ o)
    (lo : o < g.bo) (hnh : NotHop g.blocks o → ∀ t, b'.fin ≠ Termin.hop t)
    (hg : BG g → BG { g with blocks := HoonMap.put g.blocks o b' })
    (hx : BG g → P g → P { g with blocks := HoonMap.put g.blocks o b' })
    (hT : ∀ b, HoonMap.get g.blocks o = some b → ∀ j ∈ finTs b.fin, ∃ j' ∈ finTs b'.fin, j'.there = j.there)
    (harg : ArgC g0 → ∀ j ∈ finJumps b'.fin, ∀ r, some r ∈ j.args → r < g.re)
    (hJ : ∀ b, HoonMap.get g.blocks o = some b → ∀ j ∈ finJumps b.fin, ∃ j' ∈ finJumps b'.fin, j'.there = j.there)
    (hS : ∀ b, HoonMap.get g.blocks o = some b → ∀ j' ∈ finJumps b'.fin, ∃ j ∈ finJumps b.fin, j.there = j'.there) :
    Up g0 { g with blocks := HoonMap.put g.blocks o b' } P :=
  Up.step u hk rfl (Nat.le_refl _) (Nat.le_refl _) (fun _ h => hasB_put h)
    (fun o' h => by simp only [HoonMap.get_put, if_neg (Nat.ne_of_lt h)])
    (fun o' h => by
      unfold HasB at h ⊢
      simp only [HoonMap.get_put] at h
      split at h
      · rename_i e; exact Or.inr (by rw [e]; exact lo)
      · exact Or.inl h)
    (fun _ h => h) (fun _ h => Or.inl h)
    (fun o' _ h => by
      by_cases e : o' = o
      · subst e
        exact ⟨b', by simp only [HoonMap.get_put, if_true], hnh h⟩
      · exact notHop_congr (by simp only [HoonMap.get_put, if_neg e]) h) hg hx (into_put_same lo hT)
    (fun h0 => (u.arg h0).step (Nat.le_refl _) (argC_put (harg h0)) (CondUp.of_eq rfl)) (reachK_put_same lo hJ)
    (fun _ _ => oldF_put hS)

/-- `GX` after one block is written that is a passed block only where the old one was, to the same
block. -/
theorem gx_put {g : Gen Map} {o : Nat} {b' : Blob}
    (hsub : ∀ y, Byp (HoonMap.put g.blocks o b') o y → Byp g.blocks o y) (h : GX g) :
    GX { g with blocks := HoonMap.put g.blocks o b' } :=
  gx_sub (g := g) rfl (fun x y hy => by
      by_cases e : x = o
      · subst e; exact hsub y hy
      · exact byp_congr (by simp only [HoonMap.get_put, if_neg e]) hy)
    (fun o' h' => by
      unfold HasB at h' ⊢
      simp only [HoonMap.get_put]
      split
      · rfl
      · exact h') h

theorem OnlyRe.same {g g' : Gen Map} (h : OnlyRe g g') :
    g'.bo = g.bo ∧ g'.blocks = g.blocks ∧ g'.tags = g.tags ∧ g'.drop = g.drop := by
  obtain ⟨k, rfl, -⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The primitives of `+fork` -/

theorem oo_ret (g : Gen Map) : Ret (oo : CM Map Nat) g fun o g' =>
    o = g.bo ∧ Up g g' NoG ∧ g'.bo = g.bo + 1 ∧ g'.re = g.re ∧ g'.blocks = g.blocks ∧ g'.tags = g.tags :=
  ⟨_, _, rfl, rfl, Up.body rfl (Nat.le_refl _) (Nat.le_succ _) rfl (fun o b h => ⟨b, h, rfl, rfl, [], rfl⟩)
    (fun _ h => h) (fun _ _ _ => trivial) (CondUp.of_eq rfl), rfl, rfl, rfl, rfl⟩

theorem idM_ret (g : Gen Map) : Ret (idM : CM Map Nat) g fun _ g' =>
    Up g g' ∧ g'.bo = g.bo ∧ g'.re = g.re ∧ g'.blocks = g.blocks ∧ g'.tags = g.tags :=
  ⟨_, _, rfl, Up.of_eq rfl (Nat.le_refl _) rfl rfl rfl (CondUp.of_eq rfl), rfl, rfl, rfl, rfl⟩

theorem getCond_ret (g : Gen Map) : Ret (getCond : CM Map (Map (Nat × List Nat))) g fun c g' =>
    g' = g ∧ c = g.cond :=
  ⟨_, _, rfl, rfl, rfl⟩

/-- **`+emir` at a made label with no block yet.** -/
theorem emir_ret (o : Nat) (b : Blob) {g : Gen Map} (hd : g.drop = false) (hn : ¬ HasB g o) (lo : o < g.bo)
    (h1 : 1 ≤ o) (hb : BG g → BlkG g b) (ha : ∀ j ∈ finJumps b.fin, ∀ r, some r ∈ j.args → r < g.re) :
    Ret (emir o b : CM Map Unit) g fun _ g' =>
      Up g g' NoG ∧ g'.bo = g.bo ∧ g'.re = g.re ∧ g'.tags = g.tags ∧ HoonMap.get g'.blocks o = some b ∧
        ∀ o', o' ≠ o → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o' := by
  refine ⟨(), { g with blocks := HoonMap.put g.blocks o b }, by simp [emir, hd],
    Up.put lo (fun _ c ec => absurd (show HasB g o by unfold HasB; rw [ec]; rfl) hn) (fun _ h => absurd h.hasB hn)
      (fun _ t h => absurd h.hasB hn) (fun h => absurd h.hasB hn)
      (fun h => absurd h hn) (fun h => h.put_hole hn lo h1 (hb h)) (fun _ _ => trivial) (into_put_hole hn) (fun _ => ha)
      (reachK_put_hole hn) (fun _ _ => oldF_put_hole hn),
    rfl, rfl, rfl, by simp only [HoonMap.get_put, if_true], fun o' h => by simp only [HoonMap.get_put, if_neg h]⟩

/-- **`+copy-tag` to two made labels with no block yet.** -/
theorem copyTag_ret {g : Gen Map} (hd : g.drop = false) {frm a b : Nat} (hf : HasT g frm) (ha : ¬ HasB g a)
    (la : a < g.bo) (hb : ¬ HasB g b) (lb : b < g.bo) :
    Ret (copyTag frm [a, b] : CM Map Unit) g fun _ g' =>
      Up g g' NoG ∧ g'.bo = g.bo ∧ g'.re = g.re ∧ g'.blocks = g.blocks ∧ HasT g' a ∧ HasT g' b ∧
        ∀ o, HasT g' o → HasT g o ∨ o = a ∨ o = b := by
  obtain ⟨region, er⟩ := Option.isSome_iff_exists.mp hf
  refine ⟨(), { g with tags := HoonMap.put (HoonMap.put g.tags a region) b region },
    by simp [copyTag, hd, er], ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun o h => ?_, fun _ h => Or.inl h, fun o h => ?_,
      fun _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ h => h, fun _ _ _ _ h => Or.inl h,
      fun h => h.body (Nat.le_refl _) (fun _ b e => ⟨b, e, rfl, rfl⟩) (fun _ h => h), fun _ _ => trivial,
      fun _ c _ _ e => ⟨c, [], e, rfl, rfl, rfl⟩, fun _ h => h,
      fun h => h.step (Nat.le_refl _) (fun _ c e => Or.inl ⟨c, e, rfl⟩) (CondUp.of_eq rfl),
      ReachK.of_below (Nat.le_refl _) fun _ _ => rfl, fun _ _ => OldF.of_below (Nat.le_refl _) fun _ _ => rfl⟩
    · unfold HasT at h ⊢
      simp only [HoonMap.get_put]
      split
      · rfl
      · split
        · rfl
        · exact h
    · unfold HasT at h ⊢
      simp only [HoonMap.get_put] at h
      split at h
      · rename_i e; exact Or.inr ⟨by rw [e]; exact lb, Or.inr (by rw [e]; exact hb)⟩
      · split at h
        · rename_i e; exact Or.inr ⟨by rw [e]; exact la, Or.inr (by rw [e]; exact ha)⟩
        · exact Or.inl h
  · unfold HasT
    simp only [HoonMap.get_put]
    split <;> simp
  · unfold HasT
    simp only [HoonMap.get_put, if_true, Option.isSome_some]
  · intro o h
    unfold HasT at h ⊢
    simp only [HoonMap.get_put] at h
    split at h
    · rename_i e; exact Or.inr (Or.inr e)
    · split at h
      · rename_i e; exact Or.inr (Or.inl e)
      · exact Or.inl h

/-- **`+insert-hop` at a tagged block with no parameter that ends in a `%hop`**, its body moved
to a made label with no block yet; `o1` is a block that does not end in a `%hop`.  The chains of
passed blocks still end when the old target of `a` does not reach `o2`. -/
theorem insertHop_ret {g : Gen Map} (hd : g.drop = false) {a o1 o2 : Nat} (ha : HopB g a) (hta : HasT g a)
    (la : a < g.bo) (hn : ¬ HasB g o2) (l2 : o2 < g.bo) (h1 : NotHop g.blocks o1) (l1 : o1 < g.bo) (p2 : 1 ≤ o2)
    (a2 : a < o2) (hr1 : RSince g (a + 1) o1 o2) :
    Ret (insertHop a o1 o2 : CM Map Unit) g fun _ g' =>
      Up g g' NoF ∧ g'.bo = g.bo ∧ g'.re = g.re ∧ g'.tags = g.tags ∧
        (∀ o', o' ≠ a → o' ≠ o2 → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o') ∧ HasB g' o2 ∧
        (ChainsEnd g.blocks → (∀ t, Byp g.blocks a t → ¬ Rch g.blocks t o2) → ChainsEnd g'.blocks) ∧
        ∀ x, x ≠ o1 → NoIn g.blocks x → NoIn g'.blocks x := by
  obtain ⟨b, e, hp, t, hfin⟩ := ha
  have na : a ≠ o2 := fun e' => hn (by unfold HasB; rw [← e', e]; rfl)
  have n1a : o1 ≠ a := fun e' => by
    obtain ⟨b1, e1, nf⟩ := h1
    rw [e', e] at e1
    cases e1
    exact nf t hfin
  have n12 : o1 ≠ o2 := fun e' => hn (e' ▸ h1.hasB)
  have u1 : Up g { g with blocks := HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩ } NoG :=
    Up.put l2 (fun _ c ec => absurd (show HasB g o2 by unfold HasB; rw [ec]; rfl) hn) (fun _ h => absurd h.hasB hn)
      (fun _ t h => absurd h.hasB hn) (fun h => absurd h.hasB hn)
      (fun h => absurd h hn) (fun h => h.put_hole hn l2 p2 (h.blk a b e).2.2) (fun _ _ => trivial) (into_put_hole hn)
      (fun h j hj r hr => h.1 a b j r e hj hr) (reachK_put_hole hn) (fun _ _ => oldF_put_hole hn)
  have nh1 : NotHop (HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a ⟨b.par, [], Termin.hop ⟨[], o1⟩⟩) o1 :=
    notHop_congr (by simp only [HoonMap.get_put, if_neg n1a, if_neg n12]) h1
  have tgt : ∀ y, Byp (HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a ⟨b.par, [], Termin.hop ⟨[], o1⟩⟩) a y →
      y = o1 := fun y hy =>
    (byp_tgt (par := b.par) (body := []) (j := ⟨[], o1⟩) hy (by simp only [HoonMap.get_put, if_true])).symm
  have u2 : Up { g with blocks := HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩ }
      { g with blocks := HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a ⟨b.par, [], Termin.hop ⟨[], o1⟩⟩ } NoF :=
    Up.put (g := { g with blocks := HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩ }) la (fun h => absurd hta h)
      (fun _ _ => ⟨hp, _, rfl⟩) (fun h => absurd hta h)
      (fun h => by
        obtain ⟨b0, e0, nf⟩ := h
        simp only [HoonMap.get_put, if_neg na] at e0
        rw [e] at e0
        cases e0
        exact absurd hfin (nf t))
      (fun _ y hy => Or.inr ⟨by rw [tgt y hy]; exact l1, by rw [tgt y hy]; exact nh1⟩)
      (fun h => h.put_blk (b := b) (by simp only [HoonMap.get_put, if_neg na]; exact e) (fun x => x)
        ⟨rfl, fun j hj => by
          have ej : j = ⟨[], o1⟩ := by simpa [finTs, finJumps] using hj
          subst ej
          obtain ⟨b1, e1⟩ := Option.isSome_iff_exists.mp (u1.blocks _ h1.hasB)
          exact ⟨(h.blk _ b1 e1).1, (h.blk _ b1 e1).2.1, fun hne => absurd rfl hne⟩⟩)
      (fun _ h => h)
      (into_put fun b0 e0 j hj => ⟨o2, ⟨[], b.body, b.fin⟩, l2, by simp [HoonMap.get_put, Ne.symm na], j, by
        simp only [HoonMap.get_put, if_neg na] at e0; rw [e] at e0; cases e0; exact hj, rfl⟩)
      (fun _ j hj r hr => by
        have ej : j = ⟨[], o1⟩ := by simpa [finJumps] using hj
        subst ej; cases hr)
      (reachK_put fun b0 e0 j hj L hL => by
        simp only [HoonMap.get_put, if_neg na] at e0; rw [e] at e0; cases e0
        rw [hfin] at hj; simp only [finJumps, List.mem_singleton] at hj; subst hj
        refine RSince.hop (b := ⟨b.par, [], Termin.hop ⟨[], o1⟩⟩) hL la (by simp only [HoonMap.get_put, if_true]) rfl ?_
        refine (RSince.lift (L := a + 1) (fun x b1 hx1 hx hb1 j1 hj1 => ?_) hr1).trans ?_
        · have xa : x ≠ a := by omega
          have xo : x ≠ o2 := fun e' => hn (by unfold HasB; rw [← e', hb1]; rfl)
          exact RSince.step (by omega) hx (by simp only [HoonMap.get_put, if_neg xa, if_neg xo]; exact hb1) hj1
            (RSince.refl _)
        · exact RSince.hop (b := ⟨[], b.body, b.fin⟩) (by omega) l2
            (by simp only [HoonMap.get_put, if_neg (Ne.symm na), if_true]) hfin
            (RSince.refl _))
      (fun ⟨_, h⟩ => h.elim)
  -- the block at `o2` is a passed one only where the block at `a` was, to the same block
  have at2 : ∀ {bl' : Map Blob} {y : Nat}, HoonMap.get bl' o2 = some ⟨[], b.body, b.fin⟩ → Byp bl' o2 y →
      Byp g.blocks a y := fun {bl' y} e2 hy => by
    obtain ⟨-, hb, j, fj, hj⟩ := byp_get hy e2
    exact hj ▸ byp_of e hp hb fj
  refine ⟨(), _, ?_, u1.toF.trans u2, rfl, rfl, rfl, fun o' h1 h2 => by simp only [HoonMap.get_put, if_neg h1, if_neg h2],
    ?_, fun he hr => ?_, fun x hx hn' => ?_⟩
  · simp [insertHop, hd, e, hfin, hp]
  · unfold HasB
    simp only [HoonMap.get_put, if_neg na.symm, if_true, Option.isSome_some]
  · have heA : ChainsEnd (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) :=
      ends_put (a := o2) he (fun o ne => by rw [HoonMap.get_put, if_neg ne]) fun t ht =>
        hr t (at2 (by simp only [HoonMap.get_put, if_true]) ht)
    exact ends_put (a := a) heA (fun o ne => by rw [HoonMap.get_put, if_neg ne]) fun t ht => by
      rw [tgt t ht]
      exact rch_nothop (notHop_congr (by simp only [HoonMap.get_put, if_neg n12]) h1) n1a
  · refine noin_put (a := a) (bl := HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩)
      (fun o ne => by simp only [HoonMap.get_put, if_neg ne]) ?_ (fun h => hx (tgt x h))
    exact noin_put (a := o2) (fun o ne => by simp only [HoonMap.get_put, if_neg ne]) hn'
      (fun h => hn' a (at2 (by simp only [HoonMap.get_put, if_true]) h))

/-- The loop of `+fork-need` returns two needs with registers below the new counter. -/
theorem forkNeedGo_ret : ∀ (ned : Need) (g : Gen Map), Ret (forkNeedGo ned : CM Map (Need × Need)) g fun p g' =>
    OnlyRe g g' ∧ NB g'.re p.1 ∧ NB g'.re p.2 ∧ (flattenNeed p.1).length = (flattenNeed ned).length ∧
      (flattenNeed p.2).length = (flattenNeed ned).length := by
  intro ned
  induction ned with
  | none => intro g; unfold forkNeedGo; exact Ret.pure ⟨OnlyRe.refl g, nb_none _, nb_none _, rfl, rfl⟩
  | this r =>
    intro g
    unfold forkNeedGo
    refine Ret.bind (ret_re g) fun r0 g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (ret_re _) fun r1 g2 h2 => ?_
    obtain ⟨rfl, rfl⟩ := h2
    exact Ret.pure ⟨(OnlyRe.succ g).trans (OnlyRe.succ _), nb_this (show g.re < g.re + 1 + 1 by omega),
      nb_this (show g.re + 1 < g.re + 1 + 1 by omega), rfl, rfl⟩
  | pair p q ihp ihq =>
    intro g
    unfold forkNeedGo
    refine Ret.bind (ihp g) fun x g1 h1 => ?_
    obtain ⟨a0, a1⟩ := x
    refine Ret.bind (ihq g1) fun y g2 h2 => ?_
    obtain ⟨c0, c1⟩ := y
    refine Ret.pure ⟨h1.1.trans h2.1, fun r hr => ?_, fun r hr => ?_,
      by simp only [flattenNeed, List.length_append, h1.2.2.2.1, h2.2.2.2.1],
      by simp only [flattenNeed, List.length_append, h1.2.2.2.2, h2.2.2.2.2]⟩
    · rcases hr with hr | hr
      · exact Nat.lt_of_lt_of_le (h1.2.1 r hr) h2.1.le
      · exact h2.2.1 r hr
    · rcases hr with hr | hr
      · exact Nat.lt_of_lt_of_le (h1.2.2.1 r hr) h2.1.le
      · exact h2.2.2.1 r hr
  | both d h t ihh iht =>
    intro g
    unfold forkNeedGo
    refine Ret.bind (ret_re g) fun r0 g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (ret_re _) fun r1 g2 h2 => ?_
    obtain ⟨rfl, rfl⟩ := h2
    refine Ret.bind (ihh _) fun x g3 h3 => ?_
    obtain ⟨a0, a1⟩ := x
    refine Ret.bind (iht g3) fun y g4 h4 => ?_
    obtain ⟨c0, c1⟩ := y
    have l3 : g.re + 1 + 1 ≤ g3.re := h3.1.le
    have l4 := h4.1.le
    refine Ret.pure ⟨((OnlyRe.succ g).trans (OnlyRe.succ _)).trans (h3.1.trans h4.1), fun r hr => ?_, fun r hr => ?_,
      by simp only [flattenNeed, List.length_cons, List.length_append, h3.2.2.2.1, h4.2.2.2.1],
      by simp only [flattenNeed, List.length_cons, List.length_append, h3.2.2.2.2, h4.2.2.2.2]⟩
    · rcases hr with hr | hr | hr
      · have : r = g.re := hr
        show r < g4.re; omega
      · exact Nat.lt_of_lt_of_le (h3.2.1 r hr) l4
      · exact h4.2.1 r hr
    · rcases hr with hr | hr | hr
      · have : r = g.re + 1 := hr
        show r < g4.re; omega
      · exact Nat.lt_of_lt_of_le (h3.2.2.1 r hr) l4
      · exact h4.2.2.1 r hr

/-- **`+fork-need` returns**: two needs with registers below the counter, two blocks with no
parameter at `o0` and `o1` that hop to one new block (the join).  The chains of passed blocks
still end when no passed block hopped to `o0` or `o1`, and no label but `o` gets one hopping to
it. -/
theorem forkNeed_ret {g : Gen Map} (hd : g.drop = false) (ned : Need) (o : Nat) {o0 o1 : Nat} (n0 : ¬ HasB g o0)
    (l0 : o0 < g.bo) (n1 : ¬ HasB g o1) (l1 : o1 < g.bo) (ne : o0 ≠ o1)
    (ho : HasB g o ∨ (1 ≤ o ∧ o < g.bo)) (p0 : 1 ≤ o0) (p1 : 1 ≤ o1) (ne0 : o ≠ o0) (ne1 : o ≠ o1) :
    Ret (forkNeed ned o o0 o1 : CM Map (Need × Need)) g fun p g' =>
      Up g g' NoG ∧ g'.drop = false ∧ NB g'.re p.1 ∧ NB g'.re p.2 ∧ g'.tags = g.tags ∧ g'.bo = g.bo + 1 ∧
        HopB g' o0 ∧ HopB g' o1 ∧ HopTo g' o0 g.bo ∧ HopTo g' o1 g.bo ∧ HasB g' g.bo ∧ HopTo g' g.bo o ∧
        (∀ o', o' ≠ o0 → o' ≠ o1 → o' ≠ g.bo → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o') ∧
        (BG g → ChainsEnd g.blocks → NoIn g.blocks o0 → NoIn g.blocks o1 →
          ChainsEnd g'.blocks ∧ ∀ x, x < g.bo → x ≠ o → NoIn g.blocks x → NoIn g'.blocks x) := by
  unfold forkNeed
  refine Ret.bind (forkNeedGo_ret ned g) fun x g1 h1 => ?_
  obtain ⟨m0, m1⟩ := x
  obtain ⟨r1, nb0, nb1, len0, len1⟩ := h1
  obtain ⟨bo1, bl1, t1, dr1⟩ := r1.same
  have d1 : g1.drop = false := dr1.trans hd
  have ho1 : HasB g1 o ∨ (1 ≤ o ∧ o < g1.bo) := by
    rcases ho with ho | ho
    · exact Or.inl (by unfold HasB at ho ⊢; rw [bl1]; exact ho)
    · exact Or.inr (by rw [bo1]; exact ho)
  refine Ret.bind (emit_ret _ d1 (blkN_hopR (th := jmp0 o) rfl ho1)) fun barg g2 h2 => ?_
  obtain ⟨rfl, u2, b2, r2, bo2, t2, e2, ne2⟩ := h2
  have d2 : g2.drop = false := u2.drop.trans d1
  have n02 : ¬ HasB g2 o0 := by unfold HasB at n0 ⊢; rw [ne2 o0 (by omega), bl1]; exact n0
  -- a kid block: a hop to the join, with as many arguments as the join has parameters
  have kid : ∀ (m : Need) (g' : Gen Map), (flattenNeed m).length = (flattenNeed ned).length →
      HoonMap.get g'.blocks g1.bo = some ⟨flattenNeed ned, [], Termin.hop (jmp0 o)⟩ → BG g' →
      BlkG g' ⟨[], [], Termin.hop ⟨(flattenNeed m).map some, g1.bo⟩⟩ := fun m g' len e' h =>
    ⟨rfl, fun j hj => by
      have ej : j = ⟨(flattenNeed m).map some, g1.bo⟩ := by simpa [finTs, finJumps] using hj
      subst ej
      refine ⟨(h.blk _ _ e').1, (h.blk _ _ e').2.1, fun hne => ⟨_, e', fun en => hne ?_⟩⟩
      have l0' : (flattenNeed m).length = 0 := by rw [len, show flattenNeed ned = [] from en]; rfl
      show (flattenNeed m).map some = []
      rw [List.length_eq_zero_iff.mp l0']; rfl⟩
  -- (track W28) the kids pass the fresh registers of `+fork-need`
  have kra : ∀ (m : Need) (g' : Gen Map), NB g1.re m → g1.re ≤ g'.re →
      ∀ j ∈ finJumps (Termin.hop ⟨(flattenNeed m).map some, g1.bo⟩), ∀ r, some r ∈ j.args → r < g'.re :=
    fun m g' hm hr j hj r hr' => by
      have ej : j = ⟨(flattenNeed m).map some, g1.bo⟩ := by simpa [finJumps] using hj
      subst ej
      obtain ⟨y, hy, ey⟩ := List.mem_map.mp hr'
      have ey' := Option.some.inj ey
      subst ey'
      exact Nat.lt_of_lt_of_le (hm y ((mem_flatten m y).mp hy)) hr
  refine Ret.bind (emir_ret o0 _ d2 n02 (by omega) p0 (kid m0 g2 len0 e2) (kra m0 g2 nb0 (Nat.le_of_eq r2.symm)))
    fun _ g3 h3 => ?_
  obtain ⟨u3, bo3, r3, t3, e3, ne3⟩ := h3
  have n13 : ¬ HasB g3 o1 := by unfold HasB at n1 ⊢; rw [ne3 o1 ne.symm, ne2 o1 (by omega), bl1]; exact n1
  refine Ret.bind (emir_ret o1 _ (u3.drop.trans d2) n13 (by omega) p1
    (kid m1 g3 len1 (by rw [ne3 _ (by omega)]; exact e2)) (kra m1 g3 nb1 (Nat.le_of_eq (r3.trans r2).symm))) fun _ g4 h4 => ?_
  obtain ⟨u4, bo4, r4, t4, e4, ne4⟩ := h4
  refine Ret.pure ⟨r1.up.weak.trans ((u2.weak.trans u3).trans u4), u4.drop.trans (u3.drop.trans d2), nb0.mono (by omega),
    nb1.mono (by omega), by rw [t4, t3, t2, t1], by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, by rw [ne4 o0 ne]; exact e3, rfl, _, rfl⟩
  · exact ⟨_, e4, rfl, _, rfl⟩
  · exact ⟨_, by rw [ne4 o0 ne]; exact e3, _, rfl, bo1⟩
  · exact ⟨_, e4, _, rfl, bo1⟩
  · unfold HasB; rw [← bo1, ne4 _ (by omega), ne3 _ (by omega), e2]; rfl
  · exact ⟨_, by rw [← bo1, ne4 _ (by omega), ne3 _ (by omega)]; exact e2, _, rfl, rfl⟩
  · intro o' h0 h1 hb
    rw [ne4 o' h1, ne3 o' h0, ne2 o' (by omega), bl1]
  · intro hbg he ni0 ni1
    have lo : o < g.bo := by
      rcases ho with ho | ho
      · obtain ⟨b0, e0⟩ := Option.isSome_iff_exists.mp ho
        exact (hbg.blk _ b0 e0).2.1
      · exact ho.2
    -- the join, then the two kids: each label written had no passed block hopping to it
    have j2 : ∀ x, x ≠ o → ¬ Byp g2.blocks g1.bo x := fun x hx h => hx (byp_tgt h e2).symm
    have k3 : ∀ x, x ≠ g1.bo → ¬ Byp g3.blocks o0 x := fun x hx h => hx (byp_tgt h e3).symm
    have k4 : ∀ x, x ≠ g1.bo → ¬ Byp g4.blocks o1 x := fun x hx h => hx (byp_tgt h e4).symm
    have in2 : ∀ x, x ≠ o → NoIn g.blocks x → NoIn g2.blocks x := fun x hx hn =>
      noin_put ne2 (by rw [bl1]; exact hn) (j2 x hx)
    have he2 : ChainsEnd g2.blocks := ends_put (a := g1.bo) (by rw [bl1]; exact he) ne2 fun t ht =>
      rch_noin (by rw [bl1]; exact hbg.noin (Nat.le_of_eq bo1.symm)) (by rw [← byp_tgt ht e2]; show o ≠ g1.bo; omega)
    have he3 : ChainsEnd g3.blocks := ends_put (a := o0) he2 ne3 fun t ht =>
      rch_noin (in2 o0 ne0.symm ni0) (by rw [← byp_tgt ht e3]; show g1.bo ≠ o0; omega)
    have he4 : ChainsEnd g4.blocks := ends_put (a := o1) he3 ne4 fun t ht =>
      rch_noin (noin_put ne3 (in2 o1 ne1.symm ni1) (k3 o1 (by omega))) (by rw [← byp_tgt ht e4]; show g1.bo ≠ o1; omega)
    exact ⟨he4, fun x hx hxo hn => noin_put ne4 (noin_put ne3 (in2 x hxo hn) (k3 x (by omega))) (k4 x (by omega))⟩

/-- **`+fork-sure` returns** (`forkNeed_ret` with the looks of the sure need). -/
theorem forkSure_ret {g : Gen Map} (hd : g.drop = false) {sur : Sure S} (hl : LokOK sur) (o : Nat) {o0 o1 : Nat}
    (n0 : ¬ HasB g o0) (l0 : o0 < g.bo) (n1 : ¬ HasB g o1) (l1 : o1 < g.bo) (ne : o0 ≠ o1)
    (ho : HasB g o ∨ (1 ≤ o ∧ o < g.bo)) (p0 : 1 ≤ o0) (p1 : 1 ≤ o1) (ne0 : o ≠ o0) (ne1 : o ≠ o1) :
    Ret (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g fun p g' =>
      Up g g' NoG ∧ g'.drop = false ∧ SOK g'.re p.1 ∧ SOK g'.re p.2 ∧ g'.tags = g.tags ∧ g'.bo = g.bo + 1 ∧
        HopB g' o0 ∧ HopB g' o1 ∧ HopTo g' o0 g.bo ∧ HopTo g' o1 g.bo ∧ HasB g' g.bo ∧ HopTo g' g.bo o ∧
        (∀ o', o' ≠ o0 → o' ≠ o1 → o' ≠ g.bo → HoonMap.get g'.blocks o' = HoonMap.get g.blocks o') ∧
        (BG g → ChainsEnd g.blocks → NoIn g.blocks o0 → NoIn g.blocks o1 →
          ChainsEnd g'.blocks ∧ ∀ x, x < g.bo → x ≠ o → NoIn g.blocks x → NoIn g'.blocks x) := by
  unfold forkSure
  refine Ret.bind (forkNeed_ret hd sur.ned o n0 l0 n1 l1 ne ho p0 p1 ne0 ne1) fun x g' h => ?_
  obtain ⟨m0, m1⟩ := x
  obtain ⟨u, d, nb0, nb1, rest⟩ := h
  exact Ret.pure ⟨u, d, ⟨hl, nb0⟩, ⟨hl, nb1⟩, rest⟩

/-! ## `+sect` -/

/-- Only the register counter and `cond` changed. -/
def OnlyRC (g g' : Gen Map) : Prop :=
  g'.blocks = g.blocks ∧ g'.tags = g.tags ∧ g'.bo = g.bo ∧ g'.drop = g.drop ∧ g.re ≤ g'.re

theorem OnlyRC.refl (g : Gen Map) : OnlyRC g g := ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem OnlyRC.trans {a b c : Gen Map} (h1 : OnlyRC a b) (h2 : OnlyRC b c) : OnlyRC a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    Nat.le_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-- (track W28) Only `re` and `cond` changed, after a growth from `g0`, with `cond`'s new sources
below `re` when `ArgC` held at `g0`. -/
theorem OnlyRC.upSince {g0 g g' : Gen Map} (u0 : Up g0 g) (h : OnlyRC g g') (hc : ArgC g0 → CondUp g g') :
    Up g0 g' :=
  Up.step u0 (k := g.bo) u0.bo h.2.2.2.1 h.2.2.2.2 (Nat.le_of_eq h.2.2.1.symm)
    (fun o hb => by unfold HasB at hb ⊢; rw [h.1]; exact hb) (fun o _ => by rw [h.1])
    (fun o hb => Or.inl (by unfold HasB at hb ⊢; rw [h.1] at hb; exact hb))
    (fun o ht => by unfold HasT at ht ⊢; rw [h.2.1]; exact ht)
    (fun o ht => Or.inl (by unfold HasT at ht ⊢; rw [h.2.1] at ht; exact ht))
    (fun o _ hn => by rw [h.1]; exact hn)
    (fun hb => hb.body (Nat.le_of_eq h.2.2.1.symm) (fun o b e => ⟨b, by rw [h.1]; exact e, rfl, rfl⟩)
      (fun o hb => by unfold HasB at hb ⊢; rw [h.1] at hb; exact hb))
    (fun _ hx => gx_sub h.2.2.1 (fun x y hy => by rw [h.1] at hy; exact hy)
      (fun o hb => by unfold HasB at hb ⊢; rw [h.1]; exact hb) hx)
    (fun x ⟨k, b, hk, e, j, hj, hx⟩ => ⟨k, b, by rw [h.2.2.1]; exact hk, by rw [h.1]; exact e, j, hj, hx⟩)
    (fun a0 => (u0.arg a0).step h.2.2.2.2 (fun y b e => Or.inl ⟨b, by rw [← h.1]; exact e, rfl⟩) (hc a0))
    (ReachK.of_below (Nat.le_of_eq h.2.2.1.symm) fun x _ => by rw [h.1])
    (fun _ _ => OldF.of_below (Nat.le_of_eq h.2.2.1.symm) fun x _ => by rw [h.1])

theorem CondUp.trans {a b c : Gen Map} (h1 : CondUp a b) (h2 : CondUp b c) (hr : b.re ≤ c.re) : CondUp a c :=
  fun k v e => (h2 k v e).elim (fun e1 => (h1 k v e1).elim Or.inl fun l => Or.inr (Nat.lt_of_lt_of_le l hr)) Or.inr

/-- (track W28) A difference of maps is part of the first. -/
theorem difM_sub {ν : Type} (a b : Map ν) {k : Nat} {v : ν} (h : HoonMap.get (difM a b) k = some v) :
    HoonMap.get a k = some v := by
  unfold difM at h
  generalize HoonMapKeys.keys b = l at h
  induction l generalizing a with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons] at h
    have := ih _ h
    rw [HoonMap.get_del] at this
    split at this
    · cases this
    · exact this

/-- (track W28) The registers the accumulator of `+sect` holds are below `R`: the targets of its
map and the arguments of the two ends. -/
def AccLt (R : Nat) (acc : SectAcc Map) : Prop :=
  (∀ df t, HoonMap.get acc.1 df = some t → t < R) ∧ (∀ x, some x ∈ acc.2.1 → x < R) ∧
    ∀ x, some x ∈ acc.2.2.1 → x < R

/-- (track W28) One step of a `rep` of `+sect` keeps the accumulator below `re`, and `cond`'s new
sources are fresh or targets of the accumulator, when the sources of `made` are below `re`. -/
theorem sectStep_lt {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)} {acc acc' : SectAcc Map} {k : Nat}
    {g g' : Gen Map} (e : sectStep rid yes made acc k g = some (acc', g'))
    (hm : ∀ k v, HoonMap.get made k = some v → v.1 < g.re) (ha : AccLt g.re acc) :
    AccLt g'.re acc' ∧ CondUp g g' ∧ g.re ≤ g'.re := by
  unfold sectStep at e
  dsimp only at e
  split at e
  · cases e; exact ⟨ha, CondUp.of_eq rfl, Nat.le_refl _⟩
  · rename_i df tag hk
    split at e
    · cases e; exact ⟨ha, CondUp.of_eq rfl, Nat.le_refl _⟩
    · split at e
      · rename_i t ht
        cases e
        refine ⟨ha, fun k' v ek => ?_, Nat.le_refl _⟩
        simp only [HoonMap.get_put] at ek
        split at ek
        · cases ek; exact Or.inr (ha.1 df t ht)
        · exact Or.inl ek
      · cases e
        have hdf : df < g.re := hm k (df, tag) hk
        refine ⟨?_, fun k' v ek => ?_, Nat.le_succ _⟩
        · cases yes
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun d t et => ?_, fun x hx => ?_, fun x hx => ?_⟩
            · simp only [HoonMap.get_put] at et
              split at et
              · cases et; exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (ha.1 d t et)
            · simp only [List.mem_cons, reduceCtorEq, false_or] at hx; exact Nat.lt_succ_of_lt (ha.2.1 x hx)
            · simp only [List.mem_cons, Option.some.injEq] at hx
              rcases hx with rfl | hx
              · exact Nat.lt_succ_of_lt hdf
              · exact Nat.lt_succ_of_lt (ha.2.2 x hx)
          · simp only [↓reduceIte]
            refine ⟨fun d t et => ?_, fun x hx => ?_, fun x hx => ?_⟩
            · simp only [HoonMap.get_put] at et
              split at et
              · cases et; exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (ha.1 d t et)
            · simp only [List.mem_cons, Option.some.injEq] at hx
              rcases hx with rfl | hx
              · exact Nat.lt_succ_of_lt hdf
              · exact Nat.lt_succ_of_lt (ha.2.1 x hx)
            · simp only [List.mem_cons, reduceCtorEq, false_or] at hx; exact Nat.lt_succ_of_lt (ha.2.2 x hx)
        · simp only [HoonMap.get_put] at ek
          split at ek
          · cases ek; exact Or.inr (Nat.lt_succ_self _)
          · exact Or.inl ek

/-- (track W28) A `rep` of `+sect`: `sectStep_lt` along the fold. -/
theorem sectFold_lt {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)} : ∀ (ks : List Nat)
    (acc acc' : SectAcc Map) (g g' : Gen Map),
    (ks.foldlM (sectStep rid yes made) acc : CM Map (SectAcc Map)) g = some (acc', g') →
    (∀ k v, HoonMap.get made k = some v → v.1 < g.re) → AccLt g.re acc →
    AccLt g'.re acc' ∧ CondUp g g' ∧ g.re ≤ g'.re
  | [], acc, acc', g, g', e, _, ha => by
    rw [List.foldlM_nil] at e; cases e; exact ⟨ha, CondUp.of_eq rfl, Nat.le_refl _⟩
  | k :: ks, acc, acc', g, g', e, hm, ha => by
    rw [List.foldlM_cons] at e
    obtain ⟨a1, g1, e1, e2⟩ := bind_some e
    obtain ⟨h1, c1, l1⟩ := sectStep_lt e1 hm ha
    obtain ⟨h2, c2, l2⟩ := sectFold_lt ks a1 acc' g1 g' e2 (fun k v e => Nat.lt_of_lt_of_le (hm k v e) l1) h1
    exact ⟨h2, c1.trans c2 l2, Nat.le_trans l1 l2⟩

/-- One step of a `rep` of `+sect` returns. -/
theorem sectStep_ret (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat)
    (g : Gen Map) : Ret (sectStep rid yes made acc k : CM Map (SectAcc Map)) g fun _ g' => OnlyRC g g' := by
  unfold Ret sectStep
  dsimp only
  split
  · exact ⟨_, _, rfl, OnlyRC.refl g⟩
  · split
    · exact ⟨_, _, rfl, OnlyRC.refl g⟩
    · split
      · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
      · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, Nat.le_succ _⟩

/-- A `rep` of `+sect` returns. -/
theorem sectFold_ret (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) : ∀ (ks : List Nat) (acc : SectAcc Map)
    (g : Gen Map), Ret (ks.foldlM (sectStep rid yes made) acc : CM Map (SectAcc Map)) g fun _ g' => OnlyRC g g'
  | [], acc, g => by rw [List.foldlM_nil]; exact Ret.pure (OnlyRC.refl g)
  | k :: ks, acc, g => by
    rw [List.foldlM_cons]
    exact Ret.bind (sectStep_ret rid yes made acc k g) fun acc' g1 h1 =>
      (sectFold_ret rid yes made ks acc' g1).mono fun _ _ h => h1.trans h

/-- The three lists of the accumulator of `+sect` (the arguments of the two ends, the parameters of
the join) grew by the same count. -/
def AccGrow (a a' : SectAcc Map) : Prop :=
  ∃ k, a'.2.1.length = a.2.1.length + k ∧ a'.2.2.1.length = a.2.2.1.length + k ∧
    a'.2.2.2.length = a.2.2.2.length + k

theorem sectStep_grow {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)} {acc acc' : SectAcc Map} {k : Nat}
    {g g' : Gen Map} (e : sectStep rid yes made acc k g = some (acc', g')) : AccGrow acc acc' := by
  unfold sectStep at e
  dsimp only at e
  split at e
  · cases e; exact ⟨0, rfl, rfl, rfl⟩
  · split at e
    · cases e; exact ⟨0, rfl, rfl, rfl⟩
    · split at e
      · cases e; exact ⟨0, rfl, rfl, rfl⟩
      · cases e
        cases yes <;> exact ⟨1, rfl, rfl, rfl⟩

theorem sectFold_grow {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)} : ∀ (ks : List Nat)
    (acc acc' : SectAcc Map) (g g' : Gen Map),
    (ks.foldlM (sectStep rid yes made) acc : CM Map (SectAcc Map)) g = some (acc', g') → AccGrow acc acc'
  | [], acc, acc', g, g', e => by rw [List.foldlM_nil] at e; cases e; exact ⟨0, rfl, rfl, rfl⟩
  | k :: ks, acc, acc', g, g', e => by
    rw [List.foldlM_cons] at e
    obtain ⟨a1, g1, e1, e2⟩ := bind_some e
    obtain ⟨k1, x1, y1, z1⟩ := sectStep_grow e1
    obtain ⟨k2, x2, y2, z2⟩ := sectFold_grow ks a1 acc' g1 g' e2
    exact ⟨k1 + k2, by omega, by omega, by omega⟩

/-- The end of a block re-pointed with new arguments to the same block, which has parameters if the
new arguments are not none. -/
theorem BG.put_args {g : Gen Map} (h : BG g) {o : Nat} {b : Blob} {t : Jmp} {args : List (Option Nat)}
    (e : HoonMap.get g.blocks o = some b) (f : b.fin = Termin.hop t)
    (ha : args ≠ [] → ∃ b', HoonMap.get g.blocks t.there = some b' ∧ b'.par ≠ []) :
    BG { g with blocks := HoonMap.put g.blocks o { b with fin := Termin.hop { t with args := args } } } :=
  h.put_blk e (fun x => x) ⟨rfl, fun j hj => by
    have ej : j = { t with args := args } := by simpa [finTs, finJumps] using hj
    subst ej
    obtain ⟨j1, j2, -⟩ := (h.blk o b e).2.2.2 t (by rw [f]; simp [finTs, finJumps])
    exact ⟨j1, j2, ha⟩⟩

theorem jabBlock_ret {g : Gen Map} {o : Nat} {b b' : Blob} {f : Blob → Option Blob}
    (e : HoonMap.get g.blocks o = some b) (ef : f b = some b') :
    Ret (jabBlock o f : CM Map Unit) g fun _ g' => g' = { g with blocks := HoonMap.put g.blocks o b' } :=
  ⟨(), _, by simp [jabBlock, e, ef], rfl⟩

/-- **The thread of `+sect` returns** when the two ends hop to one block, which is there and has
no tag: only those three blocks change, each keeping where it hops.  Track W19: the three are made
since `g0` (the `%6`'s start: the ends are its `o-0`, `o-1`, the join `+fork-need`'s `barg`), and
the step is composed from `g0` (`Up.putSince`): it writes the join's parameters and the ends'
arguments, which no growth of old blocks allows. -/
theorem sectThread_ret {g0 g : Gen Map} (u0 : Up g0 g) {rid o0 o1 tgt : Nat} {cB cW : Map (Nat × List Nat)}
    {b0 b1 : Blob} {t0 t1 : Jmp} (e0 : HoonMap.get g.blocks o0 = some b0) (f0 : b0.fin = Termin.hop t0)
    (e1 : HoonMap.get g.blocks o1 = some b1) (f1 : b1.fin = Termin.hop t1) (h0 : t0.there = tgt)
    (h1 : t1.there = tgt) (ht : HasB g tgt) (nt : ¬ HasT g tgt) (l0 : o0 < g.bo) (l1 : o1 < g.bo) (lt : tgt < g.bo)
    (n01 : o0 ≠ o1) (n0t : o0 ≠ tgt) (n1t : o1 ≠ tgt) (c0 : g0.bo ≤ o0) (c1 : g0.bo ≤ o1) (ct : g0.bo ≤ tgt)
    (hW : ArgC g0 → ∀ k v, HoonMap.get cW k = some v → v.1 < g.re) :
    Ret (sectThread rid o0 o1 cB cW : CM Map Unit) g fun _ g' =>
      Up g0 g' ∧ g'.bo = g.bo ∧ g'.tags = g.tags ∧ g.re ≤ g'.re ∧ (∀ o, HasB g o → HasB g' o) ∧
        (∀ o, o ≠ o0 → o ≠ o1 → o ≠ tgt → HoonMap.get g'.blocks o = HoonMap.get g.blocks o) ∧
        (∀ x, Into g x → Into g' x) ∧ ReachK g g' ∧ OldF g g' ∧ (BG g → BG g') := by
  obtain ⟨bt, et⟩ := Option.isSome_iff_exists.mp ht
  have key : ∀ (m0 m1 : Map (Nat × List Nat)), (ArgC g0 → ∀ k v, HoonMap.get m0 k = some v → v.1 < g.re) →
      (ArgC g0 → ∀ k v, HoonMap.get m1 k = some v → v.1 < g.re) → Ret (do
      let acc ← (HoonMapKeys.keys m0).foldlM (sectStep rid true m0)
        ((HoonMap.empty, t0.args, t1.args, bt.par) : SectAcc Map)
      let acc ← (HoonMapKeys.keys m1).foldlM (sectStep rid false m1) acc
      jabBlock tgt (fun b => some { b with par := acc.2.2.2 })
      jabBlock o0 (lensHop acc.2.1)
      jabBlock o1 (lensHop acc.2.2.1) : CM Map Unit) g fun _ g' =>
        Up g0 g' ∧ g'.bo = g.bo ∧ g'.tags = g.tags ∧ g.re ≤ g'.re ∧ (∀ o, HasB g o → HasB g' o) ∧
          (∀ o, o ≠ o0 → o ≠ o1 → o ≠ tgt → HoonMap.get g'.blocks o = HoonMap.get g.blocks o) ∧
          (∀ x, Into g x → Into g' x) ∧ ReachK g g' ∧ OldF g g' ∧ (BG g → BG g') := by
    intro m0 m1 hm0 hm1
    refine Ret.bind ((sectFold_ret rid true m0 _ _ g).spec fun _ _ e =>
      And.intro (sectFold_grow _ _ _ _ _ e) (sectFold_lt _ _ _ _ _ e)) fun acc1 g1 r1 => ?_
    refine Ret.bind ((sectFold_ret rid false m1 _ acc1 g1).spec fun _ _ e =>
      And.intro (sectFold_grow _ _ _ _ _ e) (sectFold_lt _ _ _ _ _ e)) fun acc2 g2 r2 => ?_
    have r := r1.1.trans r2.1
    obtain ⟨k1, x1, y1, z1⟩ := r1.2.1
    obtain ⟨k2, x2, y2, z2⟩ := r2.2.1
    -- (track W28) the accumulator's registers and `cond`'s new sources are below `re`
    have A2 : ArgC g0 → AccLt g2.re acc2 ∧ CondUp g g2 := fun a0 => by
      have hg := u0.arg a0
      obtain ⟨a1, c1, l1⟩ := r1.2.2 (hm0 a0) ⟨fun _ _ e => by simp [HoonMap.get_empty] at e,
        fun x hx => hg.1 o0 b0 t0 x e0 (by rw [f0]; simp [finJumps]) hx,
        fun x hx => hg.1 o1 b1 t1 x e1 (by rw [f1]; simp [finJumps]) hx⟩
      obtain ⟨a2, c2, l2⟩ := r2.2.2 (fun k v e => Nat.lt_of_lt_of_le (hm1 a0 k v e) l1) a1
      exact ⟨a2, c1.trans c2 l2⟩
    have x1' : acc1.2.1.length = t0.args.length + k1 := x1
    have y1' : acc1.2.2.1.length = t1.args.length + k1 := y1
    have z1' : acc1.2.2.2.length = bt.par.length + k1 := z1
    have ga0 : acc2.2.1.length = t0.args.length + (k1 + k2) := by omega
    have ga1 : acc2.2.2.1.length = t1.args.length + (k1 + k2) := by omega
    have gp : acc2.2.2.2.length = bt.par.length + (k1 + k2) := by omega
    -- the join has parameters after the thread if it had, or if an end has new arguments
    have parK : bt.par ≠ [] → acc2.2.2.2 ≠ [] := fun hp en => hp (List.eq_nil_of_length_eq_zero (by
      rw [en, List.length_nil] at gp; omega))
    have argK : ∀ (t : Jmp) (args : List (Option Nat)), args.length = t.args.length + (k1 + k2) → args ≠ [] →
        (t.args ≠ [] → bt.par ≠ []) → acc2.2.2.2 ≠ [] := fun t args la hne hold en => by
      by_cases ht : t.args = []
      · rw [ht, List.length_nil] at la
        rw [en, List.length_nil] at gp
        exact hne (List.eq_nil_of_length_eq_zero (by omega))
      · exact parK (hold ht) en
    have et2 : HoonMap.get g2.blocks tgt = some bt := by rw [r.1]; exact et
    have nt2 : ¬ HasT g2 tgt := by unfold HasT at nt ⊢; rw [r.2.1]; exact nt
    refine Ret.bind (jabBlock_ret et2 rfl) fun _ g3 e3 => ?_
    have T3 : ∀ b, HoonMap.get g2.blocks tgt = some b → ∀ j ∈ finTs b.fin,
        ∃ j' ∈ finTs ({ bt with par := acc2.2.2.2 } : Blob).fin, j'.there = j.there := fun b eb j hj => by
      rw [et2] at eb; cases eb; exact ⟨j, hj, rfl⟩
    have J3 : ∀ b, HoonMap.get g2.blocks tgt = some b → ∀ j ∈ finJumps b.fin,
        ∃ j' ∈ finJumps ({ bt with par := acc2.2.2.2 } : Blob).fin, j'.there = j.there := fun b eb j hj => by
      rw [et2] at eb; cases eb; exact ⟨j, hj, rfl⟩
    have S3 : ∀ b, HoonMap.get g2.blocks tgt = some b → ∀ j' ∈ finJumps ({ bt with par := acc2.2.2.2 } : Blob).fin,
        ∃ j ∈ finJumps b.fin, j.there = j'.there := fun b eb j hj => by
      rw [et2] at eb; cases eb; exact ⟨j, hj, rfl⟩
    have hg3 : BG g2 → BG { g2 with blocks := HoonMap.put g2.blocks tgt { bt with par := acc2.2.2.2 } } :=
      fun h => h.put_blk et2 parK (h.blk _ _ et2).2.2
    have u3 : Up g0 g3 := by
      rw [e3]
      have sub : ∀ y, Byp (HoonMap.put g2.blocks tgt { bt with par := acc2.2.2.2 }) tgt y → Byp g2.blocks tgt y :=
        fun y hy => by
          obtain ⟨hp, hb, j, fj, hj⟩ := byp_get (b := { bt with par := acc2.2.2.2 }) hy
            (by simp only [HoonMap.get_put, if_true])
          exact hj ▸ byp_of et2 (Classical.byContradiction fun hn => parK hn hp) hb fj
      exact Up.putSince (OnlyRC.upSince u0 r fun a0 => (A2 a0).2) ct (by rw [r.2.2.1]; exact lt)
        (fun ⟨b, eb, nf⟩ => by rw [et2] at eb; cases eb; exact nf)
        hg3 (fun _ => gx_put sub) T3
        (fun a0 j hj x hx => Nat.lt_of_lt_of_le ((u0.arg a0).1 tgt bt j x et hj hx) r.2.2.2.2) J3 S3
    have k3 : ReachK g g3 := by
      rw [e3]
      exact (ReachK.of_below (Nat.le_of_eq r.2.2.1.symm) fun x _ => by rw [r.1]).trans
        (reachK_put_same (by rw [r.2.2.1]; exact lt) J3)
    have i3 : ∀ x, Into g x → Into g3 x := fun x h => by
      rw [e3]
      refine into_put_same (by rw [r.2.2.1]; exact lt) T3 x ?_
      obtain ⟨k, b, hk, eb, rest⟩ := h
      exact ⟨k, b, by rw [r.2.2.1]; exact hk, by rw [r.1]; exact eb, rest⟩
    have et3 : HoonMap.get g3.blocks tgt = some { bt with par := acc2.2.2.2 } := by
      rw [e3]; simp only [HoonMap.get_put, if_true]
    -- an end with arguments met the join with parameters before the thread
    have old : ∀ {gx : Gen Map} {o : Nat} {b : Blob} {t : Jmp}, BG gx → HoonMap.get gx.blocks o = some b →
        b.fin = Termin.hop t → t.there = tgt → (∀ p, HoonMap.get gx.blocks tgt = some p → p.par ≠ [] → acc2.2.2.2 ≠ []) →
        t.args ≠ [] → acc2.2.2.2 ≠ [] := fun {gx o b t} h eb fb ht hp hne => by
      obtain ⟨-, -, ja⟩ := (h.blk o b eb).2.2.2 t (by rw [fb]; simp [finTs, finJumps])
      obtain ⟨p, ep, pp⟩ := ja hne
      rw [ht] at ep
      exact hp p ep pp
    have e03 : HoonMap.get g3.blocks o0 = some b0 := by
      rw [e3]; simp only [HoonMap.get_put, if_neg n0t]; rw [r.1]; exact e0
    have e13 : HoonMap.get g3.blocks o1 = some b1 := by
      rw [e3]; simp only [HoonMap.get_put, if_neg n1t]; rw [r.1]; exact e1
    have bo3 : g3.bo = g.bo := by rw [e3]; exact r.2.2.1
    refine Ret.bind (jabBlock_ret (b' := { b0 with fin := Termin.hop { t0 with args := acc2.2.1 } }) e03
      (by unfold lensHop; rw [f0])) fun _ g4 e4 => ?_
    have T4 : ∀ b, HoonMap.get g3.blocks o0 = some b → ∀ j ∈ finTs b.fin,
        ∃ j' ∈ finTs ({ b0 with fin := Termin.hop { t0 with args := acc2.2.1 } } : Blob).fin, j'.there = j.there :=
      fun b eb j hj => by
        rw [e03] at eb; cases eb; rw [f0] at hj
        simp only [finTs, finJumps, List.mem_singleton] at hj ⊢; subst hj; exact ⟨_, rfl, rfl⟩
    have J4 : ∀ b, HoonMap.get g3.blocks o0 = some b → ∀ j ∈ finJumps b.fin,
        ∃ j' ∈ finJumps ({ b0 with fin := Termin.hop { t0 with args := acc2.2.1 } } : Blob).fin, j'.there = j.there :=
      fun b eb j hj => by
        rw [e03] at eb; cases eb; rw [f0] at hj
        simp only [finJumps, List.mem_singleton] at hj ⊢; subst hj; exact ⟨_, rfl, rfl⟩
    have S4 : ∀ b, HoonMap.get g3.blocks o0 = some b →
        ∀ j' ∈ finJumps ({ b0 with fin := Termin.hop { t0 with args := acc2.2.1 } } : Blob).fin,
        ∃ j ∈ finJumps b.fin, j.there = j'.there := fun b eb j hj => by
      rw [e03] at eb; cases eb
      simp only [finJumps, List.mem_singleton] at hj; subst hj
      exact ⟨t0, by rw [f0]; simp [finJumps], rfl⟩
    have hg4 : BG g3 → BG { g3 with blocks := HoonMap.put g3.blocks o0 { b0 with fin := Termin.hop { t0 with args := acc2.2.1 } } } :=
      fun h => h.put_args e03 f0 fun hne => by
          rw [h0]
          refine ⟨_, et3, ?_⟩
          by_cases ht : t0.args = []
          · exact argK t0 _ ga0 hne (fun x => absurd ht x)
          · exact old h e03 f0 h0 (fun p ep pp => by rw [et3] at ep; cases ep; exact pp) ht
    have u4 : Up g0 g4 := by
      rw [e4]
      have sub : ∀ y, Byp (HoonMap.put g3.blocks o0 { b0 with fin := Termin.hop { t0 with args := acc2.2.1 } }) o0 y →
          Byp g3.blocks o0 y := fun y hy => by
        obtain ⟨hp, hb, j, fj, hj⟩ := byp_get (b := { b0 with fin := Termin.hop { t0 with args := acc2.2.1 } }) hy
          (by simp only [HoonMap.get_put, if_true])
        cases fj
        exact hj ▸ (byp_of e03 hp hb f0 : Byp g3.blocks o0 t0.there)
      exact Up.putSince u3 c0 (by rw [bo3]; exact l0)
        (fun ⟨b, eb, nf⟩ => by rw [e03] at eb; cases eb; exact absurd f0 (nf t0))
        hg4 (fun _ => gx_put sub) T4
        (fun a0 j hj x hx => by
          have ej : j = { t0 with args := acc2.2.1 } := by simpa [finJumps] using hj
          subst ej; rw [e3]; exact (A2 a0).1.2.1 x hx) J4 S4
    have et4 : HoonMap.get g4.blocks tgt = some { bt with par := acc2.2.2.2 } := by
      rw [e4]; simp only [HoonMap.get_put, if_neg (Ne.symm n0t)]; exact et3
    have e14 : HoonMap.get g4.blocks o1 = some b1 := by
      rw [e4]; simp only [HoonMap.get_put, if_neg n01.symm]; exact e13
    have bo4 : g4.bo = g.bo := by rw [e4]; exact bo3
    refine (jabBlock_ret (b' := { b1 with fin := Termin.hop { t1 with args := acc2.2.2.1 } }) e14
      (by unfold lensHop; rw [f1])).mono fun _ g5 e5 => ?_
    have T5 : ∀ b, HoonMap.get g4.blocks o1 = some b → ∀ j ∈ finTs b.fin,
        ∃ j' ∈ finTs ({ b1 with fin := Termin.hop { t1 with args := acc2.2.2.1 } } : Blob).fin, j'.there = j.there :=
      fun b eb j hj => by
        rw [e14] at eb; cases eb; rw [f1] at hj
        simp only [finTs, finJumps, List.mem_singleton] at hj ⊢; subst hj; exact ⟨_, rfl, rfl⟩
    have J5 : ∀ b, HoonMap.get g4.blocks o1 = some b → ∀ j ∈ finJumps b.fin,
        ∃ j' ∈ finJumps ({ b1 with fin := Termin.hop { t1 with args := acc2.2.2.1 } } : Blob).fin, j'.there = j.there :=
      fun b eb j hj => by
        rw [e14] at eb; cases eb; rw [f1] at hj
        simp only [finJumps, List.mem_singleton] at hj ⊢; subst hj; exact ⟨_, rfl, rfl⟩
    have S5 : ∀ b, HoonMap.get g4.blocks o1 = some b →
        ∀ j' ∈ finJumps ({ b1 with fin := Termin.hop { t1 with args := acc2.2.2.1 } } : Blob).fin,
        ∃ j ∈ finJumps b.fin, j.there = j'.there := fun b eb j hj => by
      rw [e14] at eb; cases eb
      simp only [finJumps, List.mem_singleton] at hj; subst hj
      exact ⟨t1, by rw [f1]; simp [finJumps], rfl⟩
    have hg5 : BG g4 → BG { g4 with blocks := HoonMap.put g4.blocks o1 { b1 with fin := Termin.hop { t1 with args := acc2.2.2.1 } } } :=
      fun h => h.put_args e14 f1 fun hne => by
          rw [h1]
          refine ⟨_, et4, ?_⟩
          by_cases ht : t1.args = []
          · exact argK t1 _ ga1 hne (fun x => absurd ht x)
          · exact old h e14 f1 h1 (fun p ep pp => by rw [et4] at ep; cases ep; exact pp) ht
    have u5 : Up g0 g5 := by
      rw [e5]
      have sub : ∀ y, Byp (HoonMap.put g4.blocks o1 { b1 with fin := Termin.hop { t1 with args := acc2.2.2.1 } }) o1 y →
          Byp g4.blocks o1 y := fun y hy => by
        obtain ⟨hp, hb, j, fj, hj⟩ := byp_get (b := { b1 with fin := Termin.hop { t1 with args := acc2.2.2.1 } }) hy
          (by simp only [HoonMap.get_put, if_true])
        cases fj
        exact hj ▸ (byp_of e14 hp hb f1 : Byp g4.blocks o1 t1.there)
      exact Up.putSince u4 c1 (by rw [bo4]; exact l1)
        (fun ⟨b, eb, nf⟩ => by rw [e14] at eb; cases eb; exact absurd f1 (nf t1))
        hg5 (fun _ => gx_put sub) T5
        (fun a0 j hj x hx => by
          have ej : j = { t1 with args := acc2.2.2.1 } := by simpa [finJumps] using hj
          subst ej; rw [e4, e3]; exact (A2 a0).1.2.2 x hx) J5 S5
    have i5 : ∀ x, Into g x → Into g5 x := fun x h => by
      rw [e5]; refine into_put_same (by rw [bo4]; exact l1) T5 x ?_
      rw [e4]; exact into_put_same (by rw [bo3]; exact l0) T4 x (i3 x h)
    refine ⟨u5, by rw [e5]; exact bo4, by rw [e5, e4, e3]; exact r.2.1, by rw [e5, e4, e3]; exact r.2.2.2.2,
      fun o h => ?_, fun o k0 k1 kt => ?_, i5, ?_, ?_, fun hb => ?_⟩
    · rw [e5]; refine hasB_put ?_
      rw [e4]; refine hasB_put ?_
      rw [e3]; refine hasB_put ?_
      unfold HasB at h ⊢; rw [r.1]; exact h
    · rw [e5]; simp only [HoonMap.get_put, if_neg k1]
      rw [e4]; simp only [HoonMap.get_put, if_neg k0]
      rw [e3]; simp only [HoonMap.get_put, if_neg kt]
      rw [r.1]
    · have k4 : ReachK g g4 := by rw [e4]; exact k3.trans (reachK_put_same (by rw [bo3]; exact l0) J4)
      rw [e5]; exact k4.trans (reachK_put_same (by rw [bo4]; exact l1) J5)
    · have o3 : OldF g g3 := by
        rw [e3]
        exact (OldF.of_below (Nat.le_of_eq r.2.2.1.symm) fun x _ => by rw [r.1]).trans (oldF_put S3)
          (Nat.le_of_eq r.2.2.1.symm)
      have o4 : OldF g g4 := by
        rw [e4]; exact o3.trans (oldF_put S4) (by rw [e3]; exact Nat.le_of_eq r.2.2.1.symm)
      rw [e5]; exact o4.trans (oldF_put S5) (by rw [e4, e3]; exact Nat.le_of_eq r.2.2.1.symm)
    · have b3 : BG g3 := by rw [e3]; exact hg3 (BG.congr r.1 r.2.2.1 hb)
      have b4 : BG g4 := by rw [e4]; exact hg4 b3
      rw [e5]; exact hg5 b4
  obtain ⟨x, g', ek, hk⟩ := key (difM g.cond cW) (difM cW cB) (fun a0 k v e => (u0.arg a0).2 k v (difM_sub _ _ e))
    (fun a0 k v e => hW a0 k v (difM_sub _ _ e))
  refine ⟨x, g', ?_, hk⟩
  unfold sectThread
  simp only [e0, e1, Option.bind_some, f0, f1, h0, h1, ne_eq, not_true_eq_false, if_false, et]
  exact ek

/-- **`+sect` returns** the fork of the two branches' needs at two new labels, when the two ends
are untagged blocks that hop to one untagged block.  Track W19: the ends and the join are made since
the `%6`'s start `g0` (the growth `W0` up to `+sect`), and the growth is given from `g0`. -/
theorem sect_ret {π π0 : Nat → Nat} {g0 g : Gen Map} (W0 : UpW g0 π0 g π) (hd : g.drop = false) {nex0 nex1 : NextL S}
    (N0 : NOK π g nex0)
    (N1 : NOK π g nex1) {o0 o1 tgt : Nat} (h0 : HopTo g o0 tgt) (h1 : HopTo g o1 tgt) (ht : HasB g tgt)
    (nt : ¬ HasT g tgt) (nu0 : ¬ HasT g o0) (nu1 : ¬ HasT g o1) (l0 : o0 < g.bo) (l1 : o1 < g.bo) (lt : tgt < g.bo)
    (n01 : o0 ≠ o1) (n0t : o0 ≠ tgt) (n1t : o1 ≠ tgt) (k0 : g0.bo ≤ o0) (k1 : g0.bo ≤ o1) (kt : g0.bo ≤ tgt)
    (rid : Nat) (region : List Nat) (cB cW : Map (Nat × List Nat))
    (hW : ArgC g0 → ∀ k v, HoonMap.get cW k = some v → v.1 < g.re) :
    Ret (sect nex0 nex1 o0 o1 (rid :: region) cB cW : CM Map (Lazy S × Nat × Nat)) g fun x g' =>
      ∃ π', UpW g0 π0 g' π' ∧ FrOff (fun x => x = o0 ∨ x = o1 ∨ x = tgt) g g' ∧ g'.drop = false ∧ Lab g' x.2.1 ∧
        Lab g' x.2.2 ∧
        x.2.2 = π' x.2.1 ∧
        x.1 = mk Sure.bunt [((x.2.1, nex0.laz), (x.2.2, nex1.laz))] [] ∧ LOK π' g' nex0.laz ∧ LOK π' g' nex1.laz := by
  unfold sect
  refine Ret.bind (emit_ret _ hd (blkN_hop N0.args N0.th)) fun o0b g1 e1 => ?_
  obtain ⟨rfl, u1, b1, r1, bo1, t1, e1, ne1⟩ := e1
  have d1 := u1.drop.trans hd
  refine Ret.bind (emit_ret _ d1 (blkN_hop N1.args (u1.blocks _ N1.th))) fun o1b g2 e2 => ?_
  obtain ⟨rfl, u2, b2, r2, bo2, t2, e2, ne2⟩ := e2
  have d2 := u2.drop.trans d1
  refine Ret.bind (setTag_ret g.bo _ g2) fun _ g3 h3 => ?_
  obtain ⟨u3', r3, bo3, t3, e3, m3⟩ := h3
  have u03 : Up g g3 := u3' g (u1.trans u2) (Nat.le_refl _) (by omega)
  have d3 := u03.drop.trans hd
  refine Ret.bind (setTag_ret g1.bo _ g3) fun _ g4 h4 => ?_
  obtain ⟨u4', r4, bo4, t4, e4, m4⟩ := h4
  have u04 : Up g g4 := u4' g u03 (by omega) (by omega)
  have d4 : g4.drop = false := u04.drop.trans hd
  refine Ret.bind (ret_get g4) fun x g4' e => ?_
  rw [e.1, e.2]
  simp only [d4, Bool.false_eq_true, if_false]
  obtain ⟨B0, E0, j0, F0, J0⟩ := u04.same o0 l0 nu0 tgt h0
  obtain ⟨B1, E1, j1, F1, J1⟩ := u04.same o1 l1 nu1 tgt h1
  have ut0 := u04.untag l0 h0.hasB nu0
  have ut1 := u04.untag l1 h1.hasB nu1
  have utt := u04.untag lt ht nt
  refine Ret.bind (sectThread_ret (W0.1.trans u04) (rid := rid) (cB := cB) (cW := cW) E0 F0 E1 F1 J0 J1
    (u04.blocks _ ht) utt (by omega) (by omega) (by omega) n01 n0t n1t k0 k1 kt
    fun a0 k v e => Nat.lt_of_lt_of_le (hW a0 k v e) u04.re) fun _ g5 h5 => ?_
  obtain ⟨u5, bo5, tg5, re5, hb5, fr5, in5, rk5, of5, bg5⟩ := h5
  rw [if_neg (not_not_intro N0.args), if_neg (not_not_intro N1.args)]
  obtain ⟨π', hy, hlt⟩ : ∃ π' : Nat → Nat, π' g.bo = g1.bo ∧ ∀ o, o < g.bo → π' o = π o :=
    ⟨fun k => if k = g.bo then g1.bo else π k, by simp, fun o ho => by simp [Nat.ne_of_lt ho]⟩
  have w : UpW g0 π0 g5 π' := ⟨u5, fun o ho => (hlt o (Nat.lt_of_lt_of_le ho W0.1.bo)).trans (W0.2 o ho)⟩
  -- a label of a need stays one: it is tagged, so it is none of the three blocks the thread writes
  have lab5 : ∀ o, Lab g4 o → Lab g5 o := fun o ⟨hb, ht', lo, hh⟩ => by
    have e : HoonMap.get g5.blocks o = HoonMap.get g4.blocks o :=
      fr5 o (fun x => ut0 (x ▸ ht')) (fun x => ut1 (x ▸ ht')) (fun x => utt (x ▸ ht'))
    obtain ⟨b, eb, rest⟩ := hh
    exact ⟨by unfold HasB at hb ⊢; rw [e]; exact hb, by unfold HasT at ht' ⊢; rw [tg5]; exact ht', by omega,
      ⟨b, by rw [e]; exact eb, rest⟩⟩
  have L5 : ∀ {l : Lazy S}, LOK π g l → LOK π' g5 l := fun h =>
    LWf.mono (fun s hs => hs.mono (Nat.le_trans u04.re re5)) (fun o ho => lab5 o (ho.up u04))
      (fun o ho => hlt o ho.2.2.1) _ h
  have eY : HoonMap.get g5.blocks g.bo = some ⟨[], [], Termin.hop nex0.th⟩ := by
    rw [fr5 _ (by omega) (by omega) (by omega), e4, e3, ne2 _ (by omega)]; exact e1
  have eN : HoonMap.get g5.blocks g1.bo = some ⟨[], [], Termin.hop nex1.th⟩ := by
    rw [fr5 _ (by omega) (by omega) (by omega), e4, e3]; exact e2
  have labY : Lab g5 g.bo :=
    ⟨by unfold HasB; rw [eY]; rfl, by unfold HasT; rw [tg5]; exact m4 _ (t3 d2), by omega, ⟨_, eY, rfl, _, rfl⟩⟩
  have labN : Lab g5 g1.bo :=
    ⟨by unfold HasB; rw [eN]; rfl, by unfold HasT; rw [tg5]; exact t4 d3, by omega, ⟨_, eN, rfl, _, rfl⟩⟩
  -- off the three labels of the thread, an untagged block below `g.bo` keeps its frame (track W20)
  have F5 : FrOff (fun x => x = o0 ∨ x = o1 ∨ x = tgt) g g5 := ⟨by have := u04.bo; omega,
    fun o h => hb5 o (u04.blocks o h), fun x b hE hx ht e => by
      obtain ⟨t4', b', ops, e', p', f', n'⟩ := (u04.frOff (E := fun _ => False)).frm x b id hx ht e
      refine ⟨by unfold HasT at t4' ⊢; rw [tg5]; exact t4', b', ops, ?_, p', f', n'⟩
      rw [fr5 x (fun h => hE (Or.inl h)) (fun h => hE (Or.inr (Or.inl h))) (fun h => hE (Or.inr (Or.inr h)))]
      exact e', Nat.le_trans u04.re re5, fun x h => in5 x (u04.into x h), u04.reach.trans rk5,
    fun hb => (u04.old gx_ex hb).trans of5 u04.bo, fun hb => bg5 (u04.gr hb)⟩
  exact Ret.pure ⟨π', w, F5, u5.drop.trans (W0.1.drop.symm.trans hd), labY, labN,
    hy.symm, rfl, L5 N0.laz, L5 N1.laz⟩

/-! ## Phase S -/

/-- No block and no tag at a label not made yet, in a state that differs from a `Below` one by its
label counter. -/
theorem below_fresh {g g' : Gen Map} (hf : Below g) (hb : g'.blocks = g.blocks) (ht : g'.tags = g.tags) {o : Nat}
    (ho : g.bo ≤ o) : ¬ HasB g' o ∧ ¬ HasT g' o :=
  ⟨fun h => by unfold HasB at h; rw [hb] at h; have := hf o (Or.inl h); omega,
    fun h => by unfold HasT at h; rw [ht] at h; have := hf o (Or.inr h); omega⟩

/-- **The branches and `+sect`** (what phases S and F share after the fork): the run of the no
branch into `o1`, of the yes branch into `o0`, `+sect`; `o0` and `o1` are untagged blocks that
hop to the untagged block `tgt`.  Over a lift (track W11).  Track W19: the three are made since the
`%6`'s start `G0` (`W0` the growth up to here), and the growth is given from `G0`. -/
theorem branchesT {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hlf : LiftRet lf)
    {rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)} (hq : RunT rq) (hr : RunT rr) {π π0 : Nat → Nat}
    {G0 : Gen Map} {g : σ} (W0 : UpW G0 π0 (HasGen.gen g) π) (hd : (HasGen.gen g).drop = false) (hf : Below (HasGen.gen g)) {l0 l1 : Lazy S} {o0 o1 tgt : Nat}
    (L0 : LOK π (HasGen.gen g) l0) (L1 : LOK π (HasGen.gen g) l1) (h0 : HopTo (HasGen.gen g) o0 tgt)
    (h1 : HopTo (HasGen.gen g) o1 tgt) (ht : HasB (HasGen.gen g) tgt) (nt : ¬ HasT (HasGen.gen g) tgt)
    (nu0 : ¬ HasT (HasGen.gen g) o0) (nu1 : ¬ HasT (HasGen.gen g) o1) (k0 : o0 < (HasGen.gen g).bo)
    (k1 : o1 < (HasGen.gen g).bo) (kt : tgt < (HasGen.gen g).bo) (n01 : o0 ≠ o1)
    (n0t : o0 ≠ tgt) (n1t : o1 ≠ tgt) (kk0 : G0.bo ≤ o0) (kk1 : G0.bo ≤ o1) (kkt : G0.bo ≤ tgt) (rid : Nat)
    (region : List Nat) {β : Type}
    {K : Lazy S × Nat × Nat → StateT σ Option β} {Q : β → σ → Prop}
    (hK : ∀ (yes nuh : Nat) (m0 m1 : Lazy S) (π' : Nat → Nat) (g' : σ), UpW G0 π0 (HasGen.gen g') π' →
      (HasGen.gen g').drop = false → Lab (HasGen.gen g') yes → Lab (HasGen.gen g') nuh → nuh = π' yes →
      LOK π' (HasGen.gen g') m0 → LOK π' (HasGen.gen g') m1 → HasGen.ok Δ g' →
      Ret (K (mk Sure.bunt [((yes, m0), (nuh, m1))] [], yes, nuh)) g' Q) (hok : HasGen.ok Δ g)
    (hE : Δ o0 ∧ Δ o1 ∧ Δ tgt) :
    Ret (do
      let condBefore ← lf getCond
      let nex1 ← rr (CGoalL.next l1 (jmp0 o1)) (rid :: region)
      let condBetween ← lf getCond
      let nex0 ← rq (CGoalL.next l0 (jmp0 o0)) (rid :: region)
      let x ← lf (sect nex0 nex1 o0 o1 (rid :: region) condBefore condBetween)
      K x : StateT σ Option β) g Q := by
  refine Ret.bind (hlf (getCond_ret (HasGen.gen g))) fun cB ga e => ?_
  have qa : HasGen.ok Δ ga := OkUp.up e.2 hok (FrOff.of_eq e.1.1) (by fbany)
  have e : HasGen.gen ga = HasGen.gen g := e.1.1
  refine Ret.bind (hr π (CGoalL.next l1 (jmp0 o1)) (rid :: region) ga (by rw [e]; exact hd) (by rw [e]; exact hf)
    (show NOK π (HasGen.gen ga) ⟨_, _⟩ by rw [e]; exact ⟨rfl, h1.hasB, L1, ntat_untag L1 nu1⟩) qa) fun nex1 g1 p1 => ?_
  obtain ⟨π1, w1, d1, n1, q1, -⟩ := p1
  rw [e] at w1
  refine Ret.bind (hlf (getCond_ret (HasGen.gen g1))) fun cW gb e' => ?_
  have qb : HasGen.ok Δ gb := OkUp.up e'.2 q1 (FrOff.of_eq e'.1.1) (by fbany)
  have eW : cW = (HasGen.gen g1).cond := e'.1.2
  have e' : HasGen.gen gb = HasGen.gen g1 := e'.1.1
  refine Ret.bind (hq π1 (CGoalL.next l0 (jmp0 o0)) (rid :: region) gb (by rw [e']; exact d1)
    (by rw [e']; exact w1.1.below hf)
    (show NOK π1 (HasGen.gen gb) ⟨_, _⟩ by rw [e']; exact ⟨rfl, w1.1.blocks _ h0.hasB, L0.upw w1, ntat_untag L0 nu0⟩) qb)
    fun nex0 g2 p2 => ?_
  obtain ⟨π2, w2, d2, n0, q2, -⟩ := p2
  rw [e'] at w2
  have u := w1.1.trans w2.1
  refine Ret.bind (hlf (sect_ret (W0.trans (w1.trans w2)) d2 n0 (n1.upw w2) (u.same o0 k0 nu0 tgt h0)
    (u.same o1 k1 nu1 tgt h1) (u.blocks _ ht)
    (u.untag kt ht nt) (u.untag k0 h0.hasB nu0) (u.untag k1 h1.hasB nu1) (Nat.lt_of_lt_of_le k0 u.bo)
    (Nat.lt_of_lt_of_le k1 u.bo) (Nat.lt_of_lt_of_le kt u.bo) n01 n0t n1t kk0 kk1 kkt rid region cB cW
    fun a0 k v ek => Nat.lt_of_lt_of_le (((W0.trans w1).1.arg a0).2 k v (eW ▸ ek)) w2.1.re))
    fun x g3 h3 => ?_
  obtain ⟨lazy, yes, nuh⟩ := x
  obtain ⟨⟨π3, w3, hb3, d3, labY, labN, hπ, ex, M0, M1⟩, t3⟩ := h3
  simp only at ex labY labN hπ
  subst ex
  -- the thread writes the three blocks the `%6` made before its branches: `ok` is off them
  exact hK yes nuh _ _ π3 g3 w3 d3 labY labN hπ M0 M1 (HasGen.ok_mono (t3 q2 (fun x h => by
    rcases h with rfl | rfl | rfl
    · exact hE.1
    · exact hE.2.1
    · exact hE.2.2) hb3 fun x e => fb_sect _ x _ e) fun _ => Or.inl)

/-- **Phase S of `%6` under `%next`**: `+fork-sure`, the branches, `+sect`, the test under
`%pick`.  Over a lift and the tail `fin` (track W11: `CM` and `CMS`). -/
theorem sixSimpleT {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hlf : LiftRet lf)
    {fin : NextL S → Lazy S → StateT σ Option (NextL S)} (hfin : FinRet fin) {cod : Bell → Option Bool}
    {rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunT rp) (hq : RunT rq) (hr : RunT rr)
    {p : Nomm} (hhp : (hinted cod p).isSome = true) {π : Nat → Nat} {laz : Lazy S} {th : Jmp} {region : List Nat}
    {g : σ} (hd : (HasGen.gen g).drop = false) (hf : Below (HasGen.gen g)) (hn : NOK π (HasGen.gen g) ⟨laz, th⟩)
    (hne : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true) (hok : HasGen.ok Δ g) {T : Nat → Prop} :
    Ret (sixNextSimpleT lf fin cod rp rq rr p laz th region) g (Post Δ π T g) := by
  unfold sixNextSimpleT
  refine Ret.bind (hlf (oo_ret (HasGen.gen g))) fun o0 g1 h1 => ?_
  obtain ⟨⟨rfl, u1, bo1, r1, bl1, t1⟩, s1⟩ := h1
  -- `ok` off the labels the `%6` makes before its branches (track W20)
  have q1 := s1.grow hok u1.frOff (by fbany)
  refine Ret.bind (hlf (oo_ret (HasGen.gen g1))) fun o1 g2 h2 => ?_
  obtain ⟨⟨rfl, u2, bo2, r2, bl2, t2⟩, s2⟩ := h2
  have q2 := ok_addL_trans u1.bo (s2.grow q1 u2.frOff (by fbany))
  have u02 := u1.trans u2
  have d2 : (HasGen.gen g2).drop = false := u02.drop.trans hd
  have nb : ∀ o, (HasGen.gen g).bo ≤ o → ¬ HasB (HasGen.gen g2) o ∧ ¬ HasT (HasGen.gen g2) o := fun o ho =>
    below_fresh hf (bl2.trans bl1) (t2.trans t1) ho
  have hl := (lwf_iff _).mp hn.laz
  have hth : th.there < (HasGen.gen g).bo := hf _ (Or.inl hn.th)
  refine Ret.bind (hlf (forkSure_ret d2 hl.1.1 th.there (nb _ (Nat.le_refl _)).1 (by omega)
    (nb (HasGen.gen g1).bo (by omega)).1 (by omega) (by omega) (Or.inl (u02.blocks _ hn.th))
    (by have := hf _ (Or.inl hn.th); omega) (by omega) (by omega) (by omega)))
    fun x g3 h3 => ?_
  obtain ⟨s0, s1⟩ := x
  obtain ⟨⟨u3, d3, k0, k1, t3, bo3, hb0, hb1, ht0, ht1, hbt, -, fr3, hE3⟩, s3⟩ := h3
  have q3 := ok_addL_trans u02.bo (s3.grow q2 u3.frOff
    (fb_forkSure _ (Or.inl (Or.inr ⟨Nat.le_refl _, by omega⟩)) (Or.inl (Or.inr ⟨by omega, by omega⟩))))
  refine Ret.bind (hlf (idM_ret (HasGen.gen g3))) fun rid g4 h4 => ?_
  obtain ⟨⟨u4, bo4, r4, bl4, t4⟩, s4⟩ := h4
  have q4 := ok_addL_trans (Nat.le_trans u02.bo u3.bo) (s4.grow q3 u4.frOff (by fbany))
  -- the two labels of `+oo` and the join have their blocks: the graph is complete again
  have u04' := (u02.trans u3).trans u4.weak
  have u04 : Up (HasGen.gen g) (HasGen.gen g4) := u04'.cond (ho := fun _ hb => u04'.old noG_ex hb) fun hbg hx => by
    have bl2' : (HasGen.gen g2).blocks = (HasGen.gen g).blocks := bl2.trans bl1
    refine ⟨fun o o1 lo => u4.blocks _ ?_, ?_⟩
    · rcases Nat.lt_or_ge o (HasGen.gen g).bo with h | h
      · exact u3.blocks _ (u02.blocks _ (hx.1 o o1 h))
      · have cs : o = (HasGen.gen g).bo ∨ o = (HasGen.gen g1).bo ∨ o = (HasGen.gen g2).bo := by omega
        rcases cs with rfl | rfl | rfl
        · exact hb0.hasB
        · exact hb1.hasB
        · exact hbt
    · rw [bl4]
      exact (hE3 (u02.gr hbg) (by rw [bl2']; exact hx.2) (by rw [bl2']; exact hbg.noin (Nat.le_refl _))
        (by rw [bl2']; exact hbg.noin (by omega))).1
  have nt4 : ∀ o, (HasGen.gen g).bo ≤ o → ¬ HasT (HasGen.gen g4) o := fun o ho h => by
    unfold HasT at h; rw [t4, t3] at h; exact (nb o ho).2 h
  have hop4 : ∀ {o t}, HopTo (HasGen.gen g3) o t → HopTo (HasGen.gen g4) o t :=
    fun ⟨b, e, r⟩ => ⟨b, by rw [bl4]; exact e, r⟩
  refine branchesT hlf (π := π) hq hr (UpW.of_up u04 π) (u4.drop.trans d3) (u04.below hf)
    (lok_ofSure (k0.mono (by omega)))
    (lok_ofSure (k1.mono (by omega))) (hop4 ht0) (hop4 ht1) (u4.blocks _ hbt) (nt4 _ (by omega))
    (nt4 _ (Nat.le_refl _)) (nt4 _ (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    rid region (fun yes nuh m0 m1 π5 g5 W d5 labY labN hπ M0 M1 q5 => ?_) q4
    ⟨Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
  exact (sixTailT hlf hfin hp hhp d5 (W.1.below hf) labY labN hπ M0 M1 (HasGen.ok_mono q5 fun _ => Or.inl)).mono
    fun nex g' h => Post.trans0 W h

theorem hasB_congr {g g' : Gen Map} {o : Nat} (h : HoonMap.get g'.blocks o = HoonMap.get g.blocks o) :
    HasB g' o ↔ HasB g o := by unfold HasB; rw [h]

theorem hasT_congr {g g' : Gen Map} (h : g'.tags = g.tags) (o : Nat) : HasT g' o ↔ HasT g o := by
  unfold HasT; rw [h]

section Fork
variable (rc : Nat)

set_option maxRecDepth 4096 in
mutual
/-- **The loop of `+fork` returns**: two good needs (the new labels in pairs by a `π'` that keeps
`π` below the old counter); the blocks at `o0` and `o1` have no parameter and end in a `%hop` if
they were tagged, and hop to one untagged block if they were not; of the labels made before, no
other gets a block, and none gets a tag.  It runs on `Up .. NoF` (the join hops to `o`, which may
have no block yet); `o0`, `o1` and every label it makes have a block at the end, and the chains of
passed blocks still end when no passed block hopped to `o0` or `o1`; no label made before but `o`
gets a passed block hopping to it. -/
theorem forkLoop_ret : ∀ (l : Lazy S) (o o0 o1 : Nat) (π : Nat → Nat) (g : Gen Map), g.drop = false → Below g →
    rc < g.re →
    LOK π g l → ¬ HasB g o0 → o0 < g.bo → ¬ HasB g o1 → o1 < g.bo → o0 ≠ o1 →
    (HasB g o ∨ (1 ≤ o ∧ o < g.bo)) → 1 ≤ o0 → 1 ≤ o1 → o ≠ o0 → o ≠ o1 →
    Ret (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) g fun p g' =>
      ∃ π', UpW g π g' π' NoF ∧ g'.drop = false ∧ LOK π' g' p.1 ∧ LOK π' g' p.2 ∧
        (HasT g o0 → HopB g' o0) ∧ (HasT g o1 → HopB g' o1) ∧
        (¬ HasT g o0 → ¬ HasT g o1 → ∃ t, HopTo g' o0 t ∧ HopTo g' o1 t ∧ HasB g' t ∧ ¬ HasT g' t ∧ t < g'.bo ∧
          g.bo ≤ t ∧ o0 ≠ t ∧ o1 ≠ t ∧ ¬ HasT g' o0 ∧ ¬ HasT g' o1) ∧
        (∀ x, x < g.bo → x ≠ o0 → x ≠ o1 → ¬ HasB g x → ¬ HasB g' x) ∧ (∀ x, x < g.bo → HasT g' x → HasT g x) ∧
        HasB g' o0 ∧ HasB g' o1 ∧ (∀ x, g.bo ≤ x → x < g'.bo → HasB g' x) ∧
        (BG g → ChainsEnd g.blocks → NoIn g.blocks o0 → NoIn g.blocks o1 →
          ChainsEnd g'.blocks ∧ ∀ x, x < g.bo → x ≠ o → NoIn g.blocks x → NoIn g'.blocks x) ∧
        RSince g' o0 o0 o ∧ RSince g' o1 o1 o
  | mk sur fk bd, o, o0, o1, π, g, hd, hf, hrc, hl, n0, l0, n1, l1, ne, ho, p0, p1, ne0, ne1 => by
    have hl' := (lwf_mk _ _ _).mp hl
    unfold forkLoop
    refine Ret.bind (forkSure_ret hd hl'.1.1 o n0 l0 n1 l1 ne ho p0 p1 ne0 ne1) fun x g1 h1 => ?_
    obtain ⟨s0, s1⟩ := x
    obtain ⟨u1, d1, k0, k1, t1, bo1, hb0, hb1, ht0, ht1, hbt, hj1, fr1, hE1⟩ := h1
    replace u1 := u1.toF
    -- (track W28c) `o0` and `o1` reach `o` through the join
    have R1 : ∀ {x}, x < g.bo → HopTo g1 x g.bo → RSince g1 x x o := fun {x} hx hx1 => by
      obtain ⟨b, e, j, f, hj⟩ := hx1
      obtain ⟨b', e', j', f', hj'⟩ := hj1
      refine RSince.hop (Nat.le_refl _) (by omega) e f ?_
      rw [hj]
      exact RSince.hop (by omega) (by omega) e' f' (by rw [hj']; exact RSince.refl _)
    have f1 := u1.below hf
    have F1 : FWf (SOK g1.re) (Lab g1) π fk :=
      FWf.mono (fun s hs => hs.mono u1.re) (fun o ho => ho.up u1) (fun _ _ => rfl) fk hl'.2.1
    refine Ret.bind (forkForks_ret fk π g1 d1 f1 (Nat.lt_of_lt_of_le hrc u1.re) F1) fun x g2 h2 => ?_
    obtain ⟨f0, f1'⟩ := x
    obtain ⟨π2, w2, d2, W0, W1, fb2, ft2, fu2, hE2⟩ := h2
    have B2 : BWf (SOK g2.re) (Lab g2) π2 bd :=
      BWf.mono (fun s hs => hs.mono (Nat.le_trans u1.re w2.1.re)) (fun o ho => ho.up (u1.trans w2.1))
        (fun o ho => w2.2 o (Nat.lt_of_lt_of_le ho.2.2.1 u1.bo)) bd hl'.2.2
    refine Ret.bind (forkBonds_ret bd π2 g2 d2 (w2.1.below f1) (Nat.lt_of_lt_of_le hrc (u1.trans w2.1).re) B2)
      fun x g3 h3 => ?_
    obtain ⟨b0, b1⟩ := x
    obtain ⟨π3, w3, d3, V0, V1, fb3, ft3, fu3, hE3⟩ := h3
    have u13 := w2.1.trans w3.1
    have nT : ∀ x, ¬ HasT g x → ¬ HasT g1 x := fun x h h' => h ((hasT_congr t1 x).mp h')
    refine Ret.pure ⟨π3, (UpW.of_up u1 π).trans (w2.trans w3), d3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, u13.blocks _ hb0.hasB,
      u13.blocks _ hb1.hasB, ?_, ?_, u13.reach _ _ _ (R1 l0 ht0), u13.reach _ _ _ (R1 l1 ht1)⟩
    · show LWf _ _ _ _
      rw [lwf_mk]
      exact ⟨k0.mono u13.re, FWf.mono (fun s hs => hs.mono w3.1.re) (fun o ho => ho.up w3.1)
        (fun o ho => w3.2 o ho.2.2.1) f0 W0, V0⟩
    · show LWf _ _ _ _
      rw [lwf_mk]
      exact ⟨k1.mono u13.re, FWf.mono (fun s hs => hs.mono w3.1.re) (fun o ho => ho.up w3.1)
        (fun o ho => w3.2 o ho.2.2.1) f1' W1, V1⟩
    · exact fun h => u13.hop o0 (by omega) ((hasT_congr t1 o0).mpr h) hb0
    · exact fun h => u13.hop o1 (by omega) ((hasT_congr t1 o1).mpr h) hb1
    · intro h0 h1
      have ntb : ¬ HasT g1 g.bo := nT _ fun h => by have := hf _ (Or.inr h); omega
      exact ⟨g.bo, u13.same o0 (by omega) (nT _ h0) _ ht0, u13.same o1 (by omega) (nT _ h1) _ ht1, u13.blocks _ hbt,
        u13.untag (by omega) hbt ntb, by have := u13.bo; omega, Nat.le_refl _, by omega, by omega,
        u13.untag (by omega) hb0.hasB (nT _ h0), u13.untag (by omega) hb1.hasB (nT _ h1)⟩
    · intro x hx h0 h1 hn
      exact fb3 x (by have := w2.1.bo; omega) (fb2 x (by omega) (fun h => hn ((hasB_congr (fr1 x h0 h1 (by omega))).mp h)))
    · intro x hx h
      exact (hasT_congr t1 x).mp (ft2 x (by omega) (ft3 x (by have := w2.1.bo; omega) h))
    · intro x h1' h2'
      rcases Nat.lt_or_ge x g1.bo with h | h
      · have ex : x = g.bo := by omega
        rw [ex]; exact u13.blocks _ hbt
      · rcases Nat.lt_or_ge x g2.bo with h' | h'
        · exact w3.1.blocks _ (fu2 x h h')
        · exact fu3 x h' h2'
    · intro hbg he ni0 ni1
      obtain ⟨e1, f1e⟩ := hE1 hbg he ni0 ni1
      have bg1 := u1.gr hbg
      obtain ⟨e2, f2e⟩ := hE2 bg1 e1
      obtain ⟨e3, f3e⟩ := hE3 (w2.1.gr bg1) e2
      exact ⟨e3, fun x hx hxo hn => f3e x (by have := w2.1.bo; omega) (f2e x (by omega) (f1e x hx hxo hn))⟩

/-- Its `spin-split` over the forks returns. -/
theorem forkForks_ret : ∀ (fk : List (ForkE S)) (π : Nat → Nat) (g : Gen Map), g.drop = false → Below g →
    rc < g.re →
    FWf (SOK g.re) (Lab g) π fk →
    Ret (forkForks rc fk : CM Map (List (ForkE S) × List (ForkE S))) g fun p g' =>
      ∃ π', UpW g π g' π' NoF ∧ g'.drop = false ∧ FWf (SOK g'.re) (Lab g') π' p.1 ∧ FWf (SOK g'.re) (Lab g') π' p.2 ∧
        (∀ x, x < g.bo → ¬ HasB g x → ¬ HasB g' x) ∧ (∀ x, x < g.bo → HasT g' x → HasT g x) ∧
        (∀ x, g.bo ≤ x → x < g'.bo → HasB g' x) ∧
        (BG g → ChainsEnd g.blocks → ChainsEnd g'.blocks ∧ ∀ x, x < g.bo → NoIn g.blocks x → NoIn g'.blocks x)
  | [], π, g, hd, hf, _, _ => by
    unfold forkForks
    exact Ret.pure ⟨π, UpW.refl g π, hd, by rw [FWf]; trivial, by rw [FWf]; trivial, fun _ _ h => h, fun _ _ h => h,
      fun x h1 h2 => absurd h1 (by omega), fun _ he => ⟨he, fun _ _ h => h⟩⟩
  | ((oy, y), (on, n)) :: rest, π, g, hd, hf, hrc, hw => by
    rw [FWf] at hw
    obtain ⟨⟨labY, labN, hπ⟩, Ly, Ln, Lr⟩ := hw
    unfold forkForks
    refine Ret.bind (oo_ret g) fun a1 g1 h1 => ?_
    obtain ⟨rfl, u1, bo1, r1, bl1, t1⟩ := h1
    replace u1 := u1.toF
    refine Ret.bind (oo_ret g1) fun a2 g2 h2 => ?_
    obtain ⟨rfl, u2, bo2, r2, bl2, t2⟩ := h2
    replace u2 := u2.toF
    refine Ret.bind (oo_ret g2) fun a3 g3 h3 => ?_
    obtain ⟨rfl, u3, bo3, r3, bl3, t3⟩ := h3
    replace u3 := u3.toF
    refine Ret.bind (oo_ret g3) fun a4 g4 h4 => ?_
    obtain ⟨rfl, u4, bo4, r4, bl4, t4⟩ := h4
    replace u4 := u4.toF
    refine Ret.bind (oo_ret g4) fun a5 g5 h5 => ?_
    obtain ⟨rfl, u5, bo5, r5, bl5, t5⟩ := h5
    replace u5 := u5.toF
    refine Ret.bind (oo_ret g5) fun a6 g6 h6 => ?_
    obtain ⟨rfl, u6, bo6, r6, bl6, t6⟩ := h6
    replace u6 := u6.toF
    have u06 : Up g g6 NoF := ((((u1.trans u2).trans u3).trans u4).trans u5).trans u6
    have B6 : g6.blocks = g.blocks := by rw [bl6, bl5, bl4, bl3, bl2, bl1]
    have T6 : g6.tags = g.tags := by rw [t6, t5, t4, t3, t2, t1]
    have d6 : g6.drop = false := u06.drop.trans hd
    have nb : ∀ o, g.bo ≤ o → ¬ HasB g6 o ∧ ¬ HasT g6 o := fun o ho => below_fresh hf B6 T6 ho
    have ly := labY.2.2.1
    have ln := labN.2.2.1
    refine Ret.bind (copyTag_ret d6 (u06.tags _ labY.2.1) (nb g.bo (Nat.le_refl _)).1 (by omega) (nb g1.bo (by omega)).1
      (by omega)) fun _ g7 h7 => ?_
    obtain ⟨u7, bo7, r7, bl7, ta7, tb7, tf7⟩ := h7
    replace u7 := u7.toF
    have d7 := u7.drop.trans d6
    have nb7 : ∀ o, g.bo ≤ o → ¬ HasB g7 o := fun o ho h => (nb o ho).1 (by unfold HasB at h ⊢; rw [bl7] at h; exact h)
    refine Ret.bind (copyTag_ret d7 ((u06.trans u7).tags _ labN.2.1) (nb7 g2.bo (by omega)) (by omega)
      (nb7 g3.bo (by omega)) (by omega)) fun _ g8 h8 => ?_
    obtain ⟨u8, bo8, r8, bl8, ta8, tb8, tf8⟩ := h8
    replace u8 := u8.toF
    have d8 := u8.drop.trans d7
    have nb8 : ∀ o, g.bo ≤ o → ¬ HasB g8 o := fun o ho h => nb7 o ho (by unfold HasB at h ⊢; rw [bl8] at h; exact h)
    have u08 : Up g g8 NoF := (u06.trans u7).trans u8
    have f8 := u08.below hf
    obtain ⟨π0, p0, p1, plt⟩ : ∃ π0 : Nat → Nat, π0 g.bo = g2.bo ∧ π0 g1.bo = g3.bo ∧ ∀ o, o < g.bo → π0 o = π o :=
      ⟨fun k => if k = g.bo then g2.bo else if k = g1.bo then g3.bo else π k, by simp,
        by simp [show g1.bo ≠ g.bo by omega], fun o ho => by simp [Nat.ne_of_lt ho, show o ≠ g1.bo by omega]⟩
    have w08 : UpW g π g8 π0 NoF := ⟨u08, plt⟩
    refine Ret.bind (forkLoop_ret y g4.bo g.bo g1.bo π0 g8 d8 f8 (Nat.lt_of_lt_of_le hrc u08.re) (LOK.upw Ly w08) (nb8 _ (Nat.le_refl _)) (by omega)
      (nb8 _ (by omega)) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)
      (by omega)) fun x g9 h9 => ?_
    obtain ⟨ly0, ly1⟩ := x
    obtain ⟨π1, w9, d9, Y0, Y1, hy0, hy1, -, fb9, ft9, hb9a, hb9b, fu9, hE9, Ry0, -⟩ := h9
    have nb9 : ∀ o, g2.bo ≤ o → o < g8.bo → ¬ HasB g9 o := fun o h1 h2 =>
      fb9 o h2 (by omega) (by omega) (nb8 o (by omega))
    refine Ret.bind (forkLoop_ret n g5.bo g2.bo g3.bo π1 g9 d9 (w9.1.below f8) (Nat.lt_of_lt_of_le hrc (u08.trans w9.1).re)
      (LOK.upw (LOK.upw Ln w08) w9)
      (nb9 _ (Nat.le_refl _) (by omega)) (by have := w9.1.bo; omega) (nb9 _ (by omega) (by omega))
      (by have := w9.1.bo; omega) (by omega) (Or.inr ⟨by omega, by have := w9.1.bo; omega⟩) (by omega) (by omega)
      (by omega) (by omega)) fun x g10 h10 => ?_
    obtain ⟨ln0, ln1⟩ := x
    obtain ⟨π2, w10, d10, N0, N1, hn0, hn1, -, fb10, ft10, hb10a, hb10b, fu10, hE10, Rn0, -⟩ := h10
    have nb10 : ∀ o, g4.bo ≤ o → o < g8.bo → ¬ HasB g10 o := fun o h1 h2 =>
      fb10 o (by have := w9.1.bo; omega) (by omega) (by omega) (nb9 o (by omega) h2)
    have u0_10 : Up g g10 NoF := (u08.trans w9.1).trans w10.1
    refine Ret.bind ((proxy_ret (u0_10.tags _ labY.2.1) (Nat.lt_of_lt_of_le hrc u0_10.re)).spec fun _ _ e =>
      proxy_same e) fun py g11 h11 => ?_
    obtain ⟨⟨-, u11, r11⟩, bl11, t11, bo11⟩ := h11
    replace u11 := u11.toF
    refine Ret.bind ((proxy_ret ((u0_10.trans u11).tags _ labN.2.1) (Nat.lt_of_lt_of_le hrc (u0_10.trans u11).re)).spec
      fun _ _ e => proxy_same e)
      fun pn g12 h12 => ?_
    obtain ⟨⟨-, u12, r12⟩, bl12, t12, bo12⟩ := h12
    replace u12 := u12.toF
    have d12 : g12.drop = false := u12.drop.trans (u11.drop.trans d10)
    refine Ret.bind (emit_ret _ d12 (blkN_twoR rfl rfl rfl
      (Or.inr (show 1 ≤ g.bo ∧ g.bo < g12.bo from ⟨by omega, by have := w9.1.bo; have := w10.1.bo; omega⟩)) rfl
      (Or.inr (show 1 ≤ g1.bo ∧ g1.bo < g12.bo from ⟨by omega, by have := w9.1.bo; have := w10.1.bo; omega⟩))))
      fun oi1y g13 h13 => ?_
    obtain ⟨rfl, u13, b13, r13, bo13, t13, e13, ne13⟩ := h13
    replace u13 := u13.toF
    have d13 := u13.drop.trans d12
    refine Ret.bind (emit_ret _ d13 (blkN_twoR rfl rfl rfl
      (Or.inr (show 1 ≤ g2.bo ∧ g2.bo < g13.bo from ⟨by omega, by have := w9.1.bo; have := w10.1.bo; omega⟩)) rfl
      (Or.inr (show 1 ≤ g3.bo ∧ g3.bo < g13.bo from ⟨by omega, by have := w9.1.bo; have := w10.1.bo; omega⟩))))
      fun oi1n g14 h14 => ?_
    obtain ⟨rfl, u14, b14, r14, bo14, t14, e14, ne14⟩ := h14
    replace u14 := u14.toF
    have d14 := u14.drop.trans d13
    have u0_14 : Up g g14 NoF := (((u0_10.trans u11).trans u12).trans u13).trans u14
    have le10 : g8.bo ≤ g10.bo := Nat.le_trans w9.1.bo w10.1.bo
    have nb14 : ∀ o, g4.bo ≤ o → o < g8.bo → ¬ HasB g14 o := fun o h1 h2 h => by
      refine nb10 o h1 h2 ?_
      unfold HasB at h ⊢
      rw [ne14 o (by omega), ne13 o (by omega), bl12, bl11] at h
      exact h
    have LY := labY.up u0_14
    have nhY : NotHop g14.blocks g12.bo :=
      ⟨_, by rw [ne14 _ (by omega)]; exact e13, fun t h => Termin.noConfusion h⟩
    -- (track W28c) the `%brz` reaches `oi2y` through the kid `o0ky` and the join
    have RY : RSince g14 (oy + 1) g12.bo g4.bo := RSince.mono (by omega)
      (RSince.step (L := g.bo) (j := jmp0 g.bo) (by have := w9.1.bo; have := w10.1.bo; omega) (by omega)
        (by rw [ne14 _ (by omega)]; exact e13) (by simp [finJumps])
        (((((w10.1.trans u11).trans u12).trans u13).trans u14).reach _ _ _ Ry0))
    refine Ret.bind (insertHop_ret d14 LY.2.2.2 LY.2.1 LY.2.2.1 (nb14 g4.bo (Nat.le_refl _) (by omega)) (by omega)
      nhY (by omega) (by omega) (by omega) RY) fun _ g15 h15 => ?_
    obtain ⟨u15, bo15, r15, t15, ne15, hb15, hE15, fn15⟩ := h15
    have d15 := u15.drop.trans d14
    have LN := labN.up (u0_14.trans u15)
    have nb15 : ¬ HasB g15 g5.bo := fun h =>
      nb14 g5.bo (by omega) (by omega) (by unfold HasB at h ⊢; rw [ne15 _ (by omega) (by omega)] at h; exact h)
    have nhN : NotHop g15.blocks g13.bo :=
      ⟨_, by rw [ne15 _ (by omega) (by omega)]; exact e14, fun t h => Termin.noConfusion h⟩
    have RN : RSince g15 (on + 1) g13.bo g5.bo := RSince.mono (by omega)
      (RSince.step (L := g2.bo) (j := jmp0 g2.bo) (by have := w9.1.bo; have := w10.1.bo; omega) (by omega)
        (by rw [ne15 _ (by omega) (by omega)]; exact e14) (by simp [finJumps])
        (((((u11.trans u12).trans u13).trans u14).trans u15).reach _ _ _ Rn0))
    refine Ret.bind (insertHop_ret d15 LN.2.2.2 LN.2.1 LN.2.2.1 nb15 (by omega) nhN (by omega) (by omega)
      (by omega) RN) fun _ g16 h16 => ?_
    obtain ⟨u16, bo16, r16, t16, ne16, hb16, hE16, fn16⟩ := h16
    have d16 := u16.drop.trans d15
    have u10_16 : Up g10 g16 NoF := ((((u11.trans u12).trans u13).trans u14).trans u15).trans u16
    have W8 : UpW g8 π0 g16 π2 NoF := w9.trans (w10.trans (UpW.of_up u10_16 π2))
    have W16 : UpW g π g16 π2 NoF := w08.trans W8
    have Lr16 : FWf (SOK g16.re) (Lab g16) π2 rest :=
      FWf.mono (fun s hs => hs.mono W16.1.re) (fun o ho => ho.up W16.1) (fun o ho => W16.2 o ho.2.2.1) rest Lr
    refine Ret.bind (forkForks_ret rest π2 g16 d16 (W16.1.below hf) (Nat.lt_of_lt_of_le hrc W16.1.re) Lr16)
      fun x g17 h17 => ?_
    obtain ⟨r0, r1'⟩ := x
    obtain ⟨π3, w17, d17, R0, R1, fb17, ft17, fu17, hE17⟩ := h17
    have W9 : UpW g9 π1 g17 π3 NoF := (w10.trans (UpW.of_up u10_16 π2)).trans w17
    have W10 : UpW g10 π2 g17 π3 NoF := (UpW.of_up u10_16 π2).trans w17
    -- no label made before the six gets a block up to the two `+insert-hop`
    have holes14 : ∀ x, x < g.bo → ¬ HasB g x → ¬ HasB g14 x := fun x hx hn h => by
      have h8 : ¬ HasB g8 x := fun h => hn (by unfold HasB at h ⊢; rw [bl8, bl7, B6] at h; exact h)
      refine fb10 x (by have := w9.1.bo; omega) (by omega) (by omega) (fb9 x (by omega) (by omega) (by omega) h8) ?_
      unfold HasB at h ⊢
      rw [ne14 x (by omega), ne13 x (by omega), bl12, bl11] at h
      exact h
    have holes15 : ∀ x, x < g.bo → ¬ HasB g x → ¬ HasB g15 x := fun x hx hn h =>
      holes14 x hx hn (by
        unfold HasB at h ⊢
        rw [ne15 x (fun e => hn (e ▸ labY.1)) (by omega)] at h
        exact h)
    have tg8 : ∀ o, HasT g7 o → HasT g8 o := u8.tags
    have lab9 : ∀ o, HasT g8 o → (HasT g8 o → HopB g9 o) → o < g8.bo → Lab g9 o := fun o h1 h2 h3 =>
      ⟨(h2 h1).hasB, w9.1.tags _ h1, Nat.lt_of_lt_of_le h3 w9.1.bo, h2 h1⟩
    have lab10 : ∀ o, HasT g9 o → (HasT g9 o → HopB g10 o) → o < g9.bo → Lab g10 o := fun o h1 h2 h3 =>
      ⟨(h2 h1).hasB, w10.1.tags _ h1, Nat.lt_of_lt_of_le h3 w10.1.bo, h2 h1⟩
    have e3 : ∀ o, o < g8.bo → π3 o = π0 o := fun o ho => ((W8.trans w17).2 o ho)
    refine Ret.pure ⟨π3, W16.trans w17, d17, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [FWf]
      exact ⟨⟨(lab9 g.bo (tg8 _ ta7) hy0 (by omega)).up W9.1,
          (lab10 g2.bo (w9.1.tags _ ta8) hn0 (by have := w9.1.bo; omega)).up W10.1,
          by rw [e3 g.bo (by omega), p0]⟩, Y0.upw W9, N0.upw W10, R0⟩
    · rw [FWf]
      exact ⟨⟨(lab9 g1.bo (tg8 _ tb7) hy1 (by omega)).up W9.1,
          (lab10 g3.bo (w9.1.tags _ tb8) hn1 (by have := w9.1.bo; omega)).up W10.1,
          by rw [e3 g1.bo (by omega), p1]⟩, Y1.upw W9, N1.upw W10, R1⟩
    · intro x hx hn
      refine fb17 x (by have := W16.1.bo; omega) ?_
      have h8 : ¬ HasB g8 x := fun h => hn (by unfold HasB at h ⊢; rw [bl8, bl7, B6] at h; exact h)
      have h10 : ¬ HasB g10 x :=
        fb10 x (by have := w9.1.bo; omega) (by omega) (by omega) (fb9 x (by omega) (by omega) (by omega) h8)
      have hxy : x ≠ oy := fun e => hn (e ▸ labY.1)
      have hxn : x ≠ on := fun e => hn (e ▸ labN.1)
      intro h
      refine h10 ?_
      unfold HasB at h ⊢
      rw [ne16 x hxn (by omega), ne15 x hxy (by omega), ne14 x (by omega), ne13 x (by omega), bl12, bl11] at h
      exact h
    · intro x hx h
      have h16 := ft17 x (by have := W16.1.bo; omega) h
      have h10 : HasT g10 x := by
        unfold HasT at h16 ⊢
        rw [t16, t15, t14, t13, t12, t11] at h16
        exact h16
      have h8 := ft9 x (by omega) (ft10 x (by have := w9.1.bo; omega) h10)
      rcases tf8 x h8 with h7 | h7 | h7
      · rcases tf7 x h7 with h6 | h6 | h6
        · exact (hasT_congr T6 x).mp h6
        · omega
        · omega
      · omega
      · omega
    · intro x h1' h2'
      rcases Nat.lt_or_ge x g16.bo with h | h
      · refine w17.1.blocks _ ?_
        have up10 : ∀ o, HasB g10 o → HasB g16 o := u10_16.blocks
        have := w9.1.bo
        have := w10.1.bo
        have cs : x = g.bo ∨ x = g1.bo ∨ x = g2.bo ∨ x = g3.bo ∨ x = g4.bo ∨ x = g5.bo ∨ (g8.bo ≤ x ∧ x < g9.bo) ∨
            (g9.bo ≤ x ∧ x < g10.bo) ∨ x = g12.bo ∨ x = g13.bo := by omega
        rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | c | c | rfl | rfl
        · exact up10 _ (w10.1.blocks _ hb9a)
        · exact up10 _ (w10.1.blocks _ hb9b)
        · exact up10 _ hb10a
        · exact up10 _ hb10b
        · exact u16.blocks _ hb15
        · exact hb16
        · exact up10 _ (w10.1.blocks _ (fu9 x c.1 c.2))
        · exact up10 _ (fu10 x c.1 c.2)
        · exact u16.blocks _ (u15.blocks _ (u14.blocks _ b13))
        · exact u16.blocks _ (u15.blocks _ b14)
      · exact fu17 x h h2'
    · intro hbg he
      have bl8' : g8.blocks = g.blocks := by rw [bl8, bl7, B6]
      have bl12' : g12.blocks = g10.blocks := by rw [bl12, bl11]
      have bg8 := u08.gr hbg
      have fresh : ∀ k, g.bo ≤ k → NoIn g8.blocks k := fun k hk => by rw [bl8']; exact hbg.noin hk
      obtain ⟨e9, f9⟩ := hE9 bg8 (by rw [bl8']; exact he) (fresh _ (Nat.le_refl _)) (fresh _ (by omega))
      obtain ⟨e10, f10⟩ := hE10 (w9.1.gr bg8) e9 (f9 _ (by omega) (by omega) (fresh _ (by omega)))
        (f9 _ (by omega) (by omega) (fresh _ (by omega)))
      have nbz13 : ∀ y, ¬ Byp g13.blocks g12.bo y := fun y h =>
        (byp_get h e13).2.2.elim fun j hj => Termin.noConfusion hj.1
      have nbz14 : ∀ y, ¬ Byp g14.blocks g13.bo y := fun y h =>
        (byp_get h e14).2.2.elim fun j hj => Termin.noConfusion hj.1
      have e13' : ChainsEnd g13.blocks := ends_put (a := g12.bo) (by rw [bl12']; exact e10) ne13
        fun t ht => absurd ht (nbz13 t)
      have e14' : ChainsEnd g14.blocks := ends_put (a := g13.bo) e13' ne14 fun t ht => absurd ht (nbz14 t)
      have e15' : ChainsEnd g15.blocks := hE15 e14' fun t ht =>
        rch_frame u0_14 hbg holes14 labY.2.2.1 labY.1 ht (show g.bo ≤ g4.bo by omega) (nb14 g4.bo (Nat.le_refl _) (by omega))
      have e16' : ChainsEnd g16.blocks := hE16 e15' fun t ht =>
        rch_frame (u0_14.trans u15) hbg holes15 labN.2.2.1 labN.1 ht (show g.bo ≤ g5.bo by omega) nb15
      obtain ⟨e17, f17⟩ := hE17 (W16.1.gr hbg) e16'
      refine ⟨e17, fun x hx hn => f17 x (by have := W16.1.bo; omega) ?_⟩
      have n10 : NoIn g10.blocks x := f10 x (by have := w9.1.bo; omega) (by omega)
        (f9 x (by omega) (by omega) (by rw [bl8']; exact hn))
      have n13 : NoIn g13.blocks x := noin_put ne13 (by rw [bl12']; exact n10) (nbz13 x)
      exact fn16 x (by omega) (fn15 x (by omega) (noin_put ne14 n13 (nbz14 x)))

/-- Its `spin-split` over the bonds returns. -/
theorem forkBonds_ret : ∀ (bd : List (Nat × Lazy S)) (π : Nat → Nat) (g : Gen Map), g.drop = false → Below g →
    rc < g.re →
    BWf (SOK g.re) (Lab g) π bd →
    Ret (forkBonds rc bd : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) g fun p g' =>
      ∃ π', UpW g π g' π' NoF ∧ g'.drop = false ∧ BWf (SOK g'.re) (Lab g') π' p.1 ∧ BWf (SOK g'.re) (Lab g') π' p.2 ∧
        (∀ x, x < g.bo → ¬ HasB g x → ¬ HasB g' x) ∧ (∀ x, x < g.bo → HasT g' x → HasT g x) ∧
        (∀ x, g.bo ≤ x → x < g'.bo → HasB g' x) ∧
        (BG g → ChainsEnd g.blocks → ChainsEnd g'.blocks ∧ ∀ x, x < g.bo → NoIn g.blocks x → NoIn g'.blocks x)
  | [], π, g, hd, hf, _, _ => by
    unfold forkBonds
    exact Ret.pure ⟨π, UpW.refl g π, hd, by rw [BWf]; trivial, by rw [BWf]; trivial, fun _ _ h => h, fun _ _ h => h,
      fun x h1 h2 => absurd h1 (by omega), fun _ he => ⟨he, fun _ _ h => h⟩⟩
  | (ob, lb) :: rest, π, g, hd, hf, hrc, hw => by
    rw [BWf] at hw
    obtain ⟨labB, Lb, Lr⟩ := hw
    unfold forkBonds
    refine Ret.bind (oo_ret g) fun a1 g1 h1 => ?_
    obtain ⟨rfl, u1, bo1, r1, bl1, t1⟩ := h1
    replace u1 := u1.toF
    refine Ret.bind (oo_ret g1) fun a2 g2 h2 => ?_
    obtain ⟨rfl, u2, bo2, r2, bl2, t2⟩ := h2
    replace u2 := u2.toF
    refine Ret.bind (oo_ret g2) fun a3 g3 h3 => ?_
    obtain ⟨rfl, u3, bo3, r3, bl3, t3⟩ := h3
    replace u3 := u3.toF
    have u03 : Up g g3 NoF := (u1.trans u2).trans u3
    have B3 : g3.blocks = g.blocks := by rw [bl3, bl2, bl1]
    have T3 : g3.tags = g.tags := by rw [t3, t2, t1]
    have d3 : g3.drop = false := u03.drop.trans hd
    have nb : ∀ o, g.bo ≤ o → ¬ HasB g3 o ∧ ¬ HasT g3 o := fun o ho => below_fresh hf B3 T3 ho
    have lb' := labB.2.2.1
    refine Ret.bind (copyTag_ret d3 (u03.tags _ labB.2.1) (nb g.bo (Nat.le_refl _)).1 (by omega) (nb g1.bo (by omega)).1
      (by omega)) fun _ g4 h4 => ?_
    obtain ⟨u4, bo4, r4, bl4, ta4, tb4, tf4⟩ := h4
    replace u4 := u4.toF
    have d4 := u4.drop.trans d3
    have nb4 : ∀ o, g.bo ≤ o → ¬ HasB g4 o := fun o ho h => (nb o ho).1 (by unfold HasB at h ⊢; rw [bl4] at h; exact h)
    have u04 : Up g g4 NoF := u03.trans u4
    have f4 := u04.below hf
    refine Ret.bind (forkLoop_ret lb g2.bo g.bo g1.bo π g4 d4 f4 (Nat.lt_of_lt_of_le hrc u04.re) (LOK.up Lb u04) (nb4 _ (Nat.le_refl _)) (by omega)
      (nb4 _ (by omega)) (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)
      (by omega)) fun x g5 h5 => ?_
    obtain ⟨l0, l1⟩ := x
    obtain ⟨π1, w5, d5, Y0, Y1, hy0, hy1, -, fb5, ft5, hb5a, hb5b, fu5, hE5, Rb0, -⟩ := h5
    have nb5 : ¬ HasB g5 g2.bo := fb5 _ (by omega) (by omega) (by omega) (nb4 _ (by omega))
    have u05 : Up g g5 NoF := u04.trans w5.1
    refine Ret.bind ((proxy_ret (u05.tags _ labB.2.1) (Nat.lt_of_lt_of_le hrc u05.re)).spec fun _ _ e => proxy_same e)
      fun p g6 h6 => ?_
    obtain ⟨⟨-, u6, r6⟩, bl6, t6, bo6⟩ := h6
    replace u6 := u6.toF
    have d6 : g6.drop = false := u6.drop.trans d5
    refine Ret.bind (emit_ret _ d6 (blkN_twoR rfl rfl rfl
      (Or.inr (show 1 ≤ g.bo ∧ g.bo < g6.bo from ⟨by omega, by have := w5.1.bo; omega⟩)) rfl
      (Or.inr (show 1 ≤ g1.bo ∧ g1.bo < g6.bo from ⟨by omega, by have := w5.1.bo; omega⟩)))) fun oi1 g7 h7 => ?_
    obtain ⟨rfl, u7, b7, r7, bo7, t7, e7, ne7⟩ := h7
    replace u7 := u7.toF
    have d7 := u7.drop.trans d6
    have u07 : Up g g7 NoF := (u05.trans u6).trans u7
    have le5 : g4.bo ≤ g5.bo := w5.1.bo
    have nb7 : ¬ HasB g7 g2.bo := fun h => nb5 (by unfold HasB at h ⊢; rw [ne7 _ (by omega), bl6] at h; exact h)
    have LB := labB.up u07
    have RB : RSince g7 (ob + 1) g6.bo g2.bo := RSince.mono (by have := labB.2.2.1; omega)
      (RSince.step (L := g.bo) (j := jmp0 g.bo) (by have := w5.1.bo; omega) (by omega) e7 (by simp [finJumps])
        ((u6.trans u7).reach _ _ _ Rb0))
    refine Ret.bind (insertHop_ret d7 LB.2.2.2 LB.2.1 LB.2.2.1 nb7 (by omega)
      ⟨_, e7, fun t h => Termin.noConfusion h⟩ (by omega) (by omega) (by have := labB.2.2.1; omega) RB)
      fun _ g8 h8 => ?_
    obtain ⟨u8, bo8, r8, t8, ne8, hb8, hE8, fn8⟩ := h8
    have d8 := u8.drop.trans d7
    have u58 : Up g5 g8 NoF := (u6.trans u7).trans u8
    have W8 : UpW g π g8 π1 NoF := (UpW.of_up u04 π).trans (w5.trans (UpW.of_up u58 π1))
    have Lr8 : BWf (SOK g8.re) (Lab g8) π1 rest :=
      BWf.mono (fun s hs => hs.mono W8.1.re) (fun o ho => ho.up W8.1) (fun o ho => W8.2 o ho.2.2.1) rest Lr
    refine Ret.bind (forkBonds_ret rest π1 g8 d8 (W8.1.below hf) (Nat.lt_of_lt_of_le hrc W8.1.re) Lr8)
      fun x g9 h9 => ?_
    obtain ⟨r0, r1'⟩ := x
    obtain ⟨π2, w9, d9, R0, R1, fb9, ft9, fu9, hE9⟩ := h9
    have W5 : UpW g5 π1 g9 π2 NoF := (UpW.of_up u58 π1).trans w9
    have holes7 : ∀ x, x < g.bo → ¬ HasB g x → ¬ HasB g7 x := fun x hx hn h => by
      have h4 : ¬ HasB g4 x := fun h => hn (by unfold HasB at h ⊢; rw [bl4, B3] at h; exact h)
      refine fb5 x (by omega) (by omega) (by omega) h4 ?_
      unfold HasB at h ⊢
      rw [ne7 x (by omega), bl6] at h
      exact h
    have lab5 : ∀ o, HasT g4 o → (HasT g4 o → HopB g5 o) → o < g4.bo → Lab g5 o := fun o h1 h2 h3 =>
      ⟨(h2 h1).hasB, w5.1.tags _ h1, Nat.lt_of_lt_of_le h3 w5.1.bo, h2 h1⟩
    refine Ret.pure ⟨π2, W8.trans w9, d9, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [BWf]
      exact ⟨(lab5 g.bo ta4 hy0 (by omega)).up W5.1, Y0.upw W5, R0⟩
    · rw [BWf]
      exact ⟨(lab5 g1.bo tb4 hy1 (by omega)).up W5.1, Y1.upw W5, R1⟩
    · intro x hx hn
      refine fb9 x (by have := W8.1.bo; omega) ?_
      have h4 : ¬ HasB g4 x := fun h => hn (by unfold HasB at h ⊢; rw [bl4, B3] at h; exact h)
      have h5 : ¬ HasB g5 x := fb5 x (by omega) (by omega) (by omega) h4
      have hxb : x ≠ ob := fun e => hn (e ▸ labB.1)
      intro h
      refine h5 ?_
      unfold HasB at h ⊢
      rw [ne8 x hxb (by omega), ne7 x (by omega), bl6] at h
      exact h
    · intro x hx h
      have h8 := ft9 x (by have := W8.1.bo; omega) h
      have h5 : HasT g5 x := by
        unfold HasT at h8 ⊢
        rw [t8, t7, t6] at h8
        exact h8
      rcases tf4 x (ft5 x (by omega) h5) with h3 | h3 | h3
      · exact (hasT_congr T3 x).mp h3
      · omega
      · omega
    · intro x h1' h2'
      rcases Nat.lt_or_ge x g8.bo with h | h
      · refine w9.1.blocks _ ?_
        have cs : x = g.bo ∨ x = g1.bo ∨ x = g2.bo ∨ (g4.bo ≤ x ∧ x < g5.bo) ∨ x = g6.bo := by omega
        rcases cs with rfl | rfl | rfl | c | rfl
        · exact u58.blocks _ hb5a
        · exact u58.blocks _ hb5b
        · exact hb8
        · exact u58.blocks _ (fu5 x c.1 c.2)
        · exact u8.blocks _ b7
      · exact fu9 x h h2'
    · intro hbg he
      have bl4' : g4.blocks = g.blocks := by rw [bl4, B3]
      have fresh : ∀ k, g.bo ≤ k → NoIn g4.blocks k := fun k hk => by rw [bl4']; exact hbg.noin hk
      obtain ⟨e5, f5⟩ := hE5 (u04.gr hbg) (by rw [bl4']; exact he) (fresh _ (Nat.le_refl _)) (fresh _ (by omega))
      have nbz7 : ∀ y, ¬ Byp g7.blocks g6.bo y := fun y h =>
        (byp_get h e7).2.2.elim fun j hj => Termin.noConfusion hj.1
      have e7' : ChainsEnd g7.blocks := ends_put (a := g6.bo) (by rw [bl6]; exact e5) ne7 fun t ht => absurd ht (nbz7 t)
      have e8' : ChainsEnd g8.blocks := hE8 e7' fun t ht =>
        rch_frame u07 hbg holes7 labB.2.2.1 labB.1 ht (show g.bo ≤ g2.bo by omega) nb7
      obtain ⟨e9, f9⟩ := hE9 (W8.1.gr hbg) e8'
      refine ⟨e9, fun x hx hn => f9 x (by have := W8.1.bo; omega) ?_⟩
      have n5 : NoIn g5.blocks x := f5 x (by omega) (by omega) (by rw [bl4']; exact hn)
      exact fn8 x (by omega) (noin_put ne7 (by rw [bl6]; exact n5) (nbz7 x))
end

end Fork

/-! ## Phase F -/

/-- **`+fork` returns** two good goals: two untagged blocks that hop to one untagged block. -/
theorem forkL_ret {π : Nat → Nat} {g : Gen Map} (hd : g.drop = false) (hf : Below g) {nex : NextL S}
    (hn : NOK π g nex) {rc : Nat} (hrc : rc < g.re) :
    Ret (forkL nex rc : CM Map (NextL S × NextL S)) g fun x g' =>
      ∃ (π' : Nat → Nat) (l0 l1 : Lazy S) (o0 o1 t : Nat),
        x = (⟨l0, jmp0 o0⟩, ⟨l1, jmp0 o1⟩) ∧ UpW g π g' π' ∧ g'.drop = false ∧ LOK π' g' l0 ∧ LOK π' g' l1 ∧
        HopTo g' o0 t ∧ HopTo g' o1 t ∧ HasB g' t ∧ ¬ HasT g' t ∧ ¬ HasT g' o0 ∧ ¬ HasT g' o1 ∧ o0 < g'.bo ∧
        o1 < g'.bo ∧ t < g'.bo ∧ o0 ≠ o1 ∧ o0 ≠ t ∧ o1 ≠ t ∧ g.bo ≤ o0 ∧ g.bo ≤ o1 ∧ g.bo ≤ t := by
  unfold forkL
  refine Ret.bind (oo_ret g) fun o0 g1 h1 => ?_
  obtain ⟨rfl, u1, bo1, r1, bl1, t1⟩ := h1
  refine Ret.bind (oo_ret g1) fun o1 g2 h2 => ?_
  obtain ⟨rfl, u2, bo2, r2, bl2, t2⟩ := h2
  rw [if_neg (not_not_intro hn.args)]
  have u02 := u1.trans u2
  have d2 : g2.drop = false := u02.drop.trans hd
  have nb : ∀ o, g.bo ≤ o → ¬ HasB g2 o ∧ ¬ HasT g2 o := fun o ho =>
    below_fresh hf (bl2.trans bl1) (t2.trans t1) ho
  refine Ret.bind ((forkLoop_ret rc nex.laz nex.th.there g.bo g1.bo π g2 d2 (u02.below hf) (Nat.lt_of_lt_of_le hrc u02.re)
    (LOK.up hn.laz u02) (nb _ (Nat.le_refl _)).1 (by omega) (nb _ (by omega)).1 (by omega) (by omega)
    (Or.inl (u02.blocks _ hn.th)) (by have := hf _ (Or.inl hn.th); omega) (by omega)
    (by have := hf _ (Or.inl hn.th); omega) (by have := hf _ (Or.inl hn.th); omega)).spec fun _ _ e => e)
    fun y g3 h3 => ?_
  obtain ⟨l0, l1⟩ := y
  obtain ⟨⟨π1, w3, d3, L0, L1, -, -, hj, -, -, hb0, hb1, fu3, hE3, -, -⟩, e3⟩ := h3
  obtain ⟨t, j0, j1, bt, nt, lt, kt, n0t, n1t, nu0, nu1⟩ := hj (nb _ (Nat.le_refl _)).2 (nb _ (by omega)).2
  have W : UpW g π g3 π1 NoF := (UpW.of_up u02.toF π).trans w3
  -- (track W28e) the whole `+fork` is simulated off its kids and join, and every label it made has a block
  have O : BG g → OldF g g3 := fun hbg => by
    have hT := hbg.tb
    rw [bo1] at e3
    obtain ⟨T3, -, -, S⟩ := sr_forkL e3 (bl2.trans bl1) (by omega) hT d2
      (fun e he => ((lwf_nodes _ hn.laz).2 e he).1.2.2.1) (hf _ (Or.inl hn.th))
    refine oldF_of_simR S (fun u h => h.1) T3 (by have := w3.1.bo; omega) W.1.blocks fun o h1 h2 => ?_
    rcases Nat.lt_or_ge o g2.bo with h' | h'
    · have cs : o = g.bo ∨ o = g1.bo := by omega
      rcases cs with rfl | rfl
      · exact hb0
      · exact hb1
    · exact fu3 o h' h2
  -- every label made since has its block and the chains end: the graph is complete again
  have U : Up g g3 := W.1.cond (ho := fun _ hbg => O hbg) fun hbg hx => by
    have bl2' : g2.blocks = g.blocks := bl2.trans bl1
    refine ⟨fun o o1 lo => ?_, ?_⟩
    · rcases Nat.lt_or_ge o g.bo with h | h
      · exact W.1.blocks _ (hx.1 o o1 h)
      · rcases Nat.lt_or_ge o g2.bo with h' | h'
        · have cs : o = g.bo ∨ o = g1.bo := by omega
          rcases cs with rfl | rfl
          · exact hb0
          · exact hb1
        · exact fu3 o h' lo
    · exact (hE3 (u02.gr hbg) (by rw [bl2']; exact hx.2) (by rw [bl2']; exact hbg.noin (Nat.le_refl _))
        (by rw [bl2']; exact hbg.noin (by omega))).1
  exact Ret.pure ⟨π1, l0, l1, g.bo, g1.bo, t, rfl, ⟨U, W.2⟩, d3, L0, L1, j0, j1, bt, nt, nu0, nu1,
    by have := w3.1.bo; omega, by have := w3.1.bo; omega, lt, by omega, n0t, n1t, Nat.le_refl _, by omega,
    by omega⟩

/-- **Phase F of `%6` under `%next`**: `+fork`, the branches, `+sect`, the test into the branch
block.  Over a lift and `+lazy-shut` (track W11: `CM` and `CMS`). -/
theorem sixForkT {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hlf : LiftRet lf)
    {shut : Nat → Lazy S → StateT σ Option (Lazy S)} (hshut : ShutRet shut) {cod : Bell → Option Bool}
    {rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunT rp) (hq : RunT rq) (hr : RunT rr)
    {p : Nomm} (hhp : (hinted cod p).isSome = true) {π : Nat → Nat} {laz : Lazy S} {th : Jmp} {region : List Nat}
    {g : σ} (hd : (HasGen.gen g).drop = false) (hf : Below (HasGen.gen g)) (hn : NOK π (HasGen.gen g) ⟨laz, th⟩)
    (hne : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = false) (hok : HasGen.ok Δ g) {T : Nat → Prop} :
    Ret (sixNextForkT lf shut cod rp rq rr p laz th region) g (Post Δ π T g) := by
  unfold sixNextForkT
  refine Ret.bind (hlf (ret_re' (HasGen.gen g))) fun rCond ga ha => ?_
  obtain ⟨⟨rfl, ua, ra, da⟩, sa⟩ := ha
  have qa := OkUp.up sa hok ua.frOff (by fbany)
  have fa := ua.below hf
  refine Ret.bind (hlf (forkL_ret (π := π) (da.trans hd) fa (hn.up ua) (rc := (HasGen.gen g).re) (by omega)))
    fun x g4 h4 => ?_
  obtain ⟨⟨π1, l0, l1, o0, o1, t, rfl, w4, d4, L0, L1, j0, j1, bt, nt, nu0, nu1, k0, k1, kt, n01, n0t, n1t, m0, m1,
    mt⟩, s4⟩ := h4
  have q4 := s4.grow qa w4.1.frOff (fb_forkL fun e he => Or.inr ((lok_nodes (hn.up ua).laz).2 e he).2)
  refine Ret.bind (hlf (idM_ret (HasGen.gen g4))) fun rid g5 h5 => ?_
  obtain ⟨⟨u5, bo5, r5, bl5, t5⟩, s5⟩ := h5
  have q5 := ok_addL_trans w4.1.bo (s5.grow q4 u5.frOff (by fbany))
  have W5 : UpW (HasGen.gen g) π (HasGen.gen g5) π1 := (UpW.of_up ua π).trans (w4.trans (UpW.of_up u5 π1))
  have nt5 : ∀ {o}, ¬ HasT (HasGen.gen g4) o → ¬ HasT (HasGen.gen g5) o := fun h h' => h ((hasT_congr t5 _).mp h')
  have hop5 : ∀ {o t}, HopTo (HasGen.gen g4) o t → HopTo (HasGen.gen g5) o t :=
    fun ⟨b, e, r⟩ => ⟨b, by rw [bl5]; exact e, r⟩
  refine branchesT hlf (π := π1) hq hr (w4.trans (UpW.of_up u5 π1)) (u5.drop.trans d4) (W5.1.below hf) (LOK.up L0 u5) (LOK.up L1 u5) (hop5 j0)
    (hop5 j1) (u5.blocks _ bt) (nt5 nt) (nt5 nu0) (nt5 nu1) (by omega) (by omega) (by omega) n01 n0t n1t
    m0 m1 mt rid region (fun yes nuh m0 m1 π6 g6 w6 d6 labY labN hπ M0 M1 q6 => ?_) q5
    ⟨Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
  have W6 : UpW (HasGen.gen g) π (HasGen.gen g6) π6 := (UpW.of_up ua π).trans w6
  have LL : LOK π6 (HasGen.gen g6) (mk Sure.bunt [((yes, m0), (nuh, m1))] []) := by
    show LWf _ _ _ _
    rw [lwf_mk, FWf, FWf, BWf]
    exact ⟨sok_bunt _, ⟨⟨labY, labN, hπ⟩, M0, M1, trivial⟩, trivial⟩
  obtain ⟨lz, elz⟩ := pastFork_isSome hhp (mk Sure.bunt [((yes, m0), (nuh, m1))] [])
  refine Ret.bind (hlf (liftO_ret elz (HasGen.gen g6))) fun lazy g' e => ?_
  obtain ⟨⟨rfl, e2⟩, s'⟩ := e
  have e2 : HasGen.gen g' = HasGen.gen g6 := e2
  have q' : HasGen.ok Δ g' := OkUp.up s' (HasGen.ok_mono q6 fun _ => Or.inl) (FrOff.of_eq e2) (by fbany)
  have Lz : LOK π6 (HasGen.gen g') lazy := by rw [e2]; exact pastFork_wf LL elz
  have d6' : (HasGen.gen g').drop = false := by rw [e2]; exact d6
  have W6' : UpW (HasGen.gen g) π (HasGen.gen g') π6 := by rw [e2]; exact W6
  have labY' : Lab (HasGen.gen g') yes := by rw [e2]; exact labY
  have labN' : Lab (HasGen.gen g') nuh := by rw [e2]; exact labN
  refine Ret.bind (hlf (emit_ret _ d6' (blkN_two rfl rfl rfl labY'.1 rfl labN'.1))) fun o g7 h7 => ?_
  obtain ⟨⟨rfl, u7, b7, r7, bo7, -⟩, s7⟩ := h7
  -- (track W27c) `+lazy-shut` writes into the test block it is given: `ok` off it
  have q7 := s7.grow q' u7.frOff (by fbany)
  have d7 := u7.drop.trans d6'
  refine Ret.bind (hshut π6 _ lazy g7 d7 b7 (Lz.up u7) q7 (Or.inr ⟨Nat.le_refl _, by omega⟩)) fun lz' g8 h8 => ?_
  obtain ⟨u8, d8, l8, q8⟩ := h8
  replace q8 := HasGen.ok_mono q8 fun _ => Or.inl
  have W8 : UpW (HasGen.gen g) π (HasGen.gen g8) π6 := W6'.trans (UpW.of_up (u7.trans u8) π6)
  have e2re : (HasGen.gen g').re = (HasGen.gen g6).re := by rw [e2]
  exact (runCopyT hlf (Lp := ofSure ⟨Need.this (HasGen.gen g).re, HoonSet.empty⟩) (th := jmp0 (HasGen.gen g').bo) hp d8
    (W8.1.below hf)
    ⟨rfl, u8.blocks _ b7, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y),
      nb_this (by have := w4.1.re; have := u5.re; have := w6.1.re; have := u7.re; have := u8.re; omega)⟩,
      ntat_ofSure _ _⟩
    l8 q8).mono fun nex g'' h => Post.trans0 W8 h

/-- **`+lazy-shut` of `CM` at the invariant.** -/
theorem shutRet_M : ShutRet (σ := Gen Map) (lazyShut (S := S) (Map := Map)) :=
  fun π o laz g hd hb hn _ _ => (lazyShut_ret hd hb hn).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2, trivial⟩

/-- **The case `%6` under `%next` from its three phases**, over a lift: phase K is `+kerf`, then
phase S at one register; the fuel `3` is enough by `LeapOK` (track W11: `CM` and `CMS`). -/
theorem sixT_of {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hlf : LiftRet lf)
    {ws : ((Nat → Bool) → StateT σ Option (NextL S)) → StateT σ Option (NextL S)} (hws : WsRet ws)
    {uns : Need → Bool} {kf : NextL S → StateT σ Option (Nat × Nat)} (hk : KerfRet kf)
    {shut : Nat → Lazy S → StateT σ Option (Lazy S)} (hshut : ShutRet shut)
    {fin : NextL S → Lazy S → StateT σ Option (NextL S)} (hfin : FinRet fin) {cod : Bell → Option Bool}
    {rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunT rp) (hq : RunT rq) (hr : RunT rr)
    {p q r : Nomm} (hhp : (hinted cod p).isSome = true) (hL : LeapOK S q r) {T : Nat → Prop} :
    ∀ (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (g : σ), (HasGen.gen g).drop = false →
      Below (HasGen.gen g) → NOK π (HasGen.gen g) ⟨laz, th⟩ → HasGen.ok Δ g →
      Ret (sixNextLT lf ws uns kf shut fin cod rp rq rr p q r 3 laz th region) g (Post Δ π T g) := by
  have base : ∀ (k : Nat) (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (g : σ),
      (HasGen.gen g).drop = false → Below (HasGen.gen g) → NOK π (HasGen.gen g) ⟨laz, th⟩ → HasGen.ok Δ g →
      leap laz q r = some Option.none →
      Ret (sixNextLT lf ws uns kf shut fin cod rp rq rr p q r (k + 2) laz th region) g (Post Δ π T g) := by
    intro k π laz th region g hd hf hn hok hleap
    unfold sixNextLT
    simp only [hleap]
    split
    · rename_i c1
      have c1' : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = false := by simpa using c1
      refine hws _ _ _ fun sf => ?_
      split
      · refine Ret.bind (hk π ⟨laz, th⟩ g hd hn hok) fun x g1 h1 => ?_
        obtain ⟨out, pro⟩ := x
        obtain ⟨u1, d1, b1, lt1, q1⟩ := h1
        rw [sixNextLC_sure]
        have hs' : HoonSet.small (HoonSet.empty : S) = true :=
          (HoonSet.small_iff _).mpr (fun x hx => absurd hx (HoonSet.mem_empty x))
        exact (sixSimpleT hlf hfin hp hq hr hhp (laz := ofSure ⟨Need.this pro, HoonSet.empty⟩) (th := jmp0 out) d1
          (u1.below hf) ⟨rfl, b1, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y), nb_this lt1⟩,
            ntat_ofSure _ _⟩
          (by simp [noneEquivalentL, ofSure, Sure.bunt, noneForks, noneBonds, hs']) q1).mono
          fun nex g' h => Post.trans0 (UpW.of_up u1 π) h
      · exact sixForkT hlf hshut hp hq hr hhp hd hf hn c1' hok
    · rename_i c1
      exact sixSimpleT hlf hfin hp hq hr hhp hd hf hn (by simpa using c1) hok
  intro π laz th region g hd hf hn hok
  obtain ⟨res, el, hres⟩ := hL (HasGen.gen g).re (Lab (HasGen.gen g)) π laz hn.laz
  cases res with
  | none => exact base 1 π laz th region g hd hf hn hok el
  | some x =>
    obtain ⟨rest, bys⟩ := x
    obtain ⟨wr, wb, e2⟩ := hres rest bys rfl
    unfold sixNextLT
    simp only [el]
    refine Ret.bind (base 0 π rest th region g hd hf ⟨hn.args, hn.th, wr, leap_ntat hL hn.laz el hn.nt⟩ hok e2) fun nex g1 h1 => ?_
    obtain ⟨π1, w1, d1, n1, q1, e1⟩ := h1
    refine (hlf (copyAll_ret bys d1 n1 (fun b hb => LOK.upw (wb b hb) w1))).mono
      fun nex' g' h => ⟨π1, w1.trans (UpW.of_up h.1.1 π1), h.1.2.1, h.1.2.2.1,
        -- (track W27c) the body frame of `copyAll` at its run (`frB_copyAll`)
        HasGen.ok_mono (h.2 q1 (fun _ (h : False) => h.elim) h.1.1.frOff fun _ e => (frB_copyAll bys e d1 n1
          fun b hb => LOK.upw (wb b hb) w1).mono fun _ h => h.elim) fun _ => Or.inl, ?_⟩
    rcases h.1.2.2.2 with ⟨rfl, e⟩ | h'
    · rw [e]; exact e1
    · exact (h'.pre w1.1).ent

/-- **The case `%6` under `%next` returns** at every `env`, `snd`, `mono` (`SixT`: phases L, K, S
and F), the instance of `sixT_of` at `CM`. -/
theorem sixT (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) : SixT S Map env snd mono := by
  intro sup p q r hpre hp hq hr Δ π laz th region g hd hf hn
  have hpre' := hpre
  rw [RunPre] at hpre'
  rw [sixNextLC_eqT]
  exact sixT_of liftRet_id wsRet_M kerfRet_M shutRet_M finRet_M hp hq hr (hinted_some p sup hpre'.1)
    (leapOK_runPre sup p q r hpre) π laz th region g hd hf hn trivial

/-! ## `+to-straight` after the top run -/

theorem bg_gen0 : BG (gen0 : Gen Map) :=
  ⟨by simp [gen0], fun o b e => by simp [gen0, HoonMap.get_empty] at e⟩

theorem gx_gen0 : GX (gen0 : Gen Map) :=
  ⟨fun o o1 lo => by simp [gen0] at lo; omega,
    fun x => Acc.intro x fun y hy => by
      obtain ⟨j, ej, -⟩ := hy
      simp [gen0, HoonMap.get_empty] at ej⟩

/-- **What `+to-straight` asks of a state at the entry `o`** (track W15): the block graph `BG`, every
jump's block is there, the chains of passed blocks end, the entry's block is there, and no block leads
to the entry (`+to-straight` moves the entry's block to `0` and deletes it at `o`; `+chase` then
`got`s every jump's block). -/
structure StraightAt (g : Gen Map) (o : Nat) : Prop where
  bg : BG g
  pres : ∀ k b, HoonMap.get g.blocks k = some b → ∀ j ∈ finTs b.fin, HasB g j.there
  ends : ChainsEnd g.blocks
  ent : HasB g o
  into : NoInto g o

/-- `StraightAt` from the complete graph `GX` (every made label has a block). -/
theorem StraightAt.of_gx {g : Gen Map} {o : Nat} (hb : BG g) (hx : GX g) (he : HasB g o) (hi : NoInto g o) :
    StraightAt g o :=
  ⟨hb, fun k b hk j hj => hx.1 _ ((hb.blk k b hk).2.2.2 j hj).1 ((hb.blk k b hk).2.2.2 j hj).2.1, hx.2, he, hi⟩

/-- **`+to-straight` answers at every need** at a state with `StraightAt` (`toStraightF_isSome`
on the moved map, `chaseOK_moved`). -/
theorem toStraightF_at {g : Gen Map} {o : Nat} (h : StraightAt g o) (ned : Need) :
    ∃ s, toStraightF g.cond g.blocks ned o = some s := by
  obtain ⟨start, es⟩ := Option.isSome_iff_exists.mp h.ent
  refine Option.isSome_iff_exists.mp (toStraightF_isSome _ es (chaseOK_moved es (fun k b hk n s z o' e => ?_)
    (fun k b hk j hj => ⟨?_, h.into k b hk j hj, h.pres k b hk j hj⟩)
    (fun k b hk j hj => ((h.bg.blk k b hk).2.2.2 j hj).2.2) h.ends))
  · have := (h.bg.blk k b hk).2.2.1
    rw [e] at this
    cases this
  · have := ((h.bg.blk k b hk).2.2.2 j hj).1
    omega

/-- **`+to-straight` returns on what `+kerf` leaves of a run's result**, at every need (track W15:
generalized in place from `[%this sub]`), from the block graph that `Up` carries (`BG`) and the two
facts it does not: every jump's block is there, and the chains of passed blocks end (for which
`acc_of_lb` gives a certificate in the labels, `StraightTotal.lean`).  `+kerf` makes the entry block,
which hops to the result's block and to which nothing jumps, and puts ops in front of bodies: the
state after it has `StraightAt` at the entry. -/
theorem toStraight_of_run {π : Nat → Nat} {g1 g2 : Gen Map} {nex : NextL S} {o sub : Nat} {ned : Need} (hbg : BG g1)
    (hn : NOK π g1 nex) (hd : g1.drop = false)
    (pres : ∀ k b, HoonMap.get g1.blocks k = some b → ∀ j ∈ finTs b.fin, HasB g1 j.there)
    (ends : ∀ x, Acc (fun t k => Byp g1.blocks k t) x) (ek : kerf nex g1 = some ((o, sub), g2)) :
    (toStraightF g2.cond g2.blocks ned o).isSome = true := by
  obtain ⟨p, g2', e2, hp, d2, u2, b2, lt2, fr⟩ :=
    kerf_ret hd (lok_nodes hn.laz).1 (lok_nodes hn.laz).2 hn.args hn.th
  rw [e2] at ek
  cases ek
  cases hp
  have B2 : BG g2 := u2.gr hbg
  have low : ∀ x, HasB g1 x → x < g1.bo := fun x hx => by
    obtain ⟨b, eb⟩ := Option.isSome_iff_exists.mp hx
    exact (hbg.blk _ b eb).2.1
  have hop_th : ∀ j : Jmp, j ∈ finTs (Termin.hop nex.th) → j = nex.th := fun j hj => by
    simpa [finTs, finJumps] using hj
  -- every jump of the new state leads to a block of the old one
  have tgt : ∀ k b, HoonMap.get g2.blocks k = some b → ∀ j ∈ finTs b.fin, HasB g1 j.there :=
    fun k b hk j hj => by
      rcases fr k b hk with ⟨-, -, hf⟩ | ⟨-, b0, e0, -, hf, -⟩
      · rw [hf] at hj
        rw [hop_th j hj]
        exact hn.th
      · rw [hf] at hj
        exact pres k b0 e0 j hj
  -- a passed block of the new state is the entry or a passed block of the old one
  have byp : ∀ x y, Byp g2.blocks x y → y < g1.bo ∧ (x = g1.bo ∨ Byp g1.blocks x y) := fun x y hxy => by
    obtain ⟨j, ej, rfl⟩ := hxy
    refine ⟨low _ (tgt x _ ej j (by simp [finTs, finJumps])), ?_⟩
    rcases fr x _ ej with ⟨hx, -, -⟩ | ⟨-, b0, e0, hp0, hf0, hb0⟩
    · exact Or.inl hx
    · refine Or.inr ⟨j, ?_, rfl⟩
      rcases b0 with ⟨par, body, fin⟩
      have hp0' : par = [] := hp0.symm
      have hf0' : fin = Termin.hop j := hf0.symm
      have hb0' : body = [] := hb0 rfl
      rw [e0, hp0', hf0', hb0']
  have A : ∀ y, Acc (fun t k => Byp g1.blocks k t) y → y < g1.bo → Acc (fun t k => Byp g2.blocks k t) y := by
    intro y hy
    induction hy with
    | intro y _ ih =>
      intro hl
      refine Acc.intro y fun z hz => ?_
      obtain ⟨zl, h⟩ := byp y z hz
      rcases h with h | h
      · omega
      · exact ih z h zl
  have SA : StraightAt g2 g1.bo :=
    ⟨B2, fun k b hk j hj => u2.blocks _ (tgt k b hk j hj),
      fun x => Acc.intro x fun z hz => A z (ends z) (byp x z hz).1, b2,
      fun k b hk j hj => Nat.ne_of_lt (low _ (tgt k b hk j hj))⟩
  obtain ⟨s, es⟩ := toStraightF_at SA ned
  rw [es]; rfl

end Comp
end SkaModel
end Formalization
