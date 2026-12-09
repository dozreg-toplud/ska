import lemmas.Ska.RunTotalLeap
import lemmas.Ska.RunTotalReach

/-!
# The run returns: `%6` under `%next` (phases S and F; track T, README Gaps 34)

The arms the case `%6` under a goal `%next` has and no other case: `+fork` (`+fork-sure`,
`+fork-need`, the loop over forks and bonds with `+copy-tag`, `+proxy`, `+insert-hop`) and `+sect`
with its thread.  Each returns, as a step of `Up`:

* `Up.put`: one block replaced, by one with no parameter that ends in a `%hop` where it was a
  tagged one of that shape, and by one that hops to the same block where it was untagged.
* `oo_ret`, `emir_ret` (a label with no block yet), `forkNeedGo_ret`, `forkNeed_ret`, `forkSure_ret`.
* **`sectThread_ret`**: the thread of `+sect` returns when the two ends hop to one block, which is
  there and has no tag (track M45: read off `+sect`'s spec, `sectThread_total`, `SectThr.fin`).
* **`sect_ret`**: `+sect` returns the fork of the two branches' needs at two new labels.
* **`sixSimpleT`**: phase S (`SixSimpleT`).
* Since T4: every step here keeps the block graph `BG` (`Up.put` takes its step; `BG.step` at
  every block for the thread of `+sect`), and **`toStraight_of_run`**: `+to-straight` returns
  on what `+kerf` leaves of a run's result, from `BG`, the presence of every jump's block and the
  ending chains of passed blocks.
* Since T5: `Up` keeps the complete graph `GX` (`RunTotal.lean`).  `+oo` does not, so `oo_ret`,
  `emir_ret`, `forkNeed_ret`, `forkSure_ret` are on `Up g g' NoG`, with conjuncts: the labels they
  make and `o0`, `o1` have blocks at the end; under `BG g` and `ChainsEnd g.blocks` (and no passed
  block hopping to `o0`, `o1`) the chains still end.  `sixSimpleT` puts the pieces together
  (`Up.cond`).  Track M49: **`forkL_ret`**, the whole `+fork` as a step of `Up`, is read off the
  exact spec (`forkLoop_specX`, `Ska/ForkSpec.lean`) and a light walk: `TK` (the mode, the
  counters, the tags and the good labels `Lab` kept) on `oo_tk`, `copyTag_tk`, `emit_tk`, `emir_tk`,
  `proxy_tk`, `insertHop_tk`, `forkSure_tk`, and the mutual `forkLoop_tk` / `forkForks_tk` /
  `forkBonds_tk` (the run returns, the good needs, new tags only at new labels).
  `gx_gen0`.
* Track W15: `NoInto g x` (no block leads to `x`; in `RunTotal.lean` since the merge with L1), `StraightAt g o` (what `+to-straight` asks of a
  state at the entry `o`: `BG`, every jump's block there, the chains end, the entry there, `NoInto`),
  `StraightAt.of_gx`, **`toStraightF_at`** (`+to-straight` answers at every need); `toStraight_of_run`
  is generalized in place over the need and goes through `toStraightF_at`.
* Track W19: the thread of `+sect` writes the join's parameters and the ends' arguments, three
  blocks its own `%6` made (the ends `o-0`, `o-1`; the join `+fork-need`'s `barg`, `g.bo ≤ t` in
  `forkL_ret`).  So `sectThread_ret`, `sect_ret` and `branchesT` take the `%6`'s
  start `g0` and give the growth from it, each write a step `Up.step` at `k := g0.bo`,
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

/-- **The thread of `+sect` returns** when the two ends hop to one block, which is there and has
no tag: only those three blocks change, each keeping where it hops.  Track W19: the three are made
since `g0` (the `%6`'s start: the ends are its `o-0`, `o-1`, the join `+fork-need`'s `barg`), and
the step is composed from `g0` (`Up.step` at `k := g0.bo`): it writes the join's parameters and the
ends' arguments, which no growth of old blocks allows.  Track M45: read off `+sect`'s spec
(`sectThread_total`, `SectThr.fin`). -/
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
  subst h0
  obtain ⟨bt, et⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨g', ths, ee, d⟩ := sectThread_total (rid := rid) (cB := cB) (cW := cW) e0 f0 e1 f1 h1 et
  refine ⟨(), g', ee, ?_⟩
  have hre : g.re ≤ g'.re := by rw [d.re]; omega
  have hbo : g'.bo = g.bo := d.bo
  have hasB : ∀ o, HasB g o → HasB g' o := fun o h => by
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨b', e'⟩ := d.fwd e
    unfold HasB; rw [e']; rfl
  -- every block keeps its jump targets
  have J : ∀ k b b', HoonMap.get g.blocks k = some b → HoonMap.get g'.blocks k = some b' →
      (∀ j ∈ finJumps b.fin, ∃ j' ∈ finJumps b'.fin, j'.there = j.there) ∧
      (∀ j' ∈ finJumps b'.fin, ∃ j ∈ finJumps b.fin, j.there = j'.there) ∧
      ∀ j ∈ finTs b.fin, ∃ j' ∈ finTs b'.fin, j'.there = j.there := fun k b b' e e' => by
    rcases (d.fin e e').2.2 with ⟨-, -, f⟩ | ⟨y, t, -, ft, tt, f⟩
    · rw [f]; exact ⟨fun j hj => ⟨j, hj, rfl⟩, fun j hj => ⟨j, hj, rfl⟩, fun j hj => ⟨j, hj, rfl⟩⟩
    · rw [f, ft]; simp [finJumps, finTs, tt]
  have hin : ∀ x, Into g x → Into g' x := fun x ⟨k, b, hk, e, j, hj, hx⟩ => by
    obtain ⟨b', e'⟩ := d.fwd e
    obtain ⟨j', hj', t'⟩ := (J k b b' e e').2.2 j hj
    exact ⟨k, b', by rw [hbo]; exact hk, e', j', hj', t'.trans hx⟩
  have hrk : ReachK g g' := ReachK.of_tgt (Nat.le_of_eq hbo.symm) fun x b _ e => by
    obtain ⟨b', e'⟩ := d.fwd e
    exact ⟨b', e', (J x b b' e e').1⟩
  have hof : OldF g g' := OldF.of_tgt (Nat.le_of_eq hbo.symm) fun x b _ e => by
    obtain ⟨b', e'⟩ := d.fwd e
    exact ⟨b', e', (J x b b' e e').2.1⟩
  -- the block graph: an end's new arguments go to the join, which has parameters then
  have hg : BG g → BG g' := fun hb => hb.step (Nat.le_of_eq hbo.symm)
    (fun t b e p => by
      obtain ⟨b', e'⟩ := d.fwd e
      refine ⟨b', e', ?_⟩
      rw [(d.fin e e').2.1]
      exact fun h => p (List.append_eq_nil_iff.mp h).2)
    (fun o b' e' => by
      obtain ⟨b, e⟩ := d.bwd e'
      rcases (d.fin e e').2.2 with ⟨-, -, f⟩ | ⟨y, t, -, ft, tt, f⟩
      · exact Or.inl ⟨b, e, f⟩
      · obtain ⟨o1', o2', -, hj⟩ := hb.blk o b e
        obtain ⟨j1, j2, ja⟩ := hj t (by rw [ft]; simp [finTs, finJumps])
        refine Or.inr ⟨o1', by rw [hbo]; exact o2', by rw [f]; rfl, fun j hj' => ?_⟩
        rw [f] at hj'
        simp only [finTs, finJumps, List.mem_singleton] at hj'
        subst hj'
        refine ⟨by rw [← tt]; exact j1, by rw [hbo, ← tt]; exact j2, fun hne => ?_⟩
        obtain ⟨bt', ebt⟩ := d.fwd et
        refine ⟨bt', ebt, ?_⟩
        rw [(d.fin et ebt).2.1, if_pos rfl]
        intro hn
        obtain ⟨n1, n2⟩ := List.append_eq_nil_iff.mp hn
        have e0 : ths = [] := by simpa [thTns] using n1
        subst e0
        obtain ⟨b2, e2, p2⟩ := ja (by simpa [thX] using hne)
        rw [tt, et] at e2
        cases e2
        exact p2 n2)
  -- every argument and every source of `cond` below `re`
  have harg : ArgC g0 → ArgC g' := fun a0 => by
    have src : ∀ y df, SectSrc g.cond rid cB cW y df → df < g.re := fun y df ⟨k, tag, ek, _⟩ => by
      cases y
      · exact hW a0 k _ (difM_some (by simpa using ek)).1
      · exact (u0.arg a0).2 k _ (difM_some (by simpa using ek)).1
    refine (u0.arg a0).step hre (fun y b' e' => ?_) fun k v e => ?_
    · obtain ⟨b, e⟩ := d.bwd e'
      rcases (d.fin e e').2.2 with ⟨-, -, f⟩ | ⟨z, t, -, ft, -, f⟩
      · exact Or.inl ⟨b, e, f⟩
      · refine Or.inr fun j hj r hr => ?_
        rw [f] at hj
        simp only [finJumps, List.mem_singleton] at hj
        subst hj
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨t', ht', e1, e2⟩ := mem_thX hr
          exact Nat.lt_of_lt_of_le (e1 ▸ src _ _ (e2 ▸ d.src t' ht')) hre
        · exact Nat.lt_of_lt_of_le ((u0.arg a0).1 y b t r e (by rw [ft]; simp [finJumps]) hr) hre
    · rcases d.cond k with h | ⟨tag, t, ht, -, h⟩
      · exact Or.inl (h ▸ e)
      · rw [h] at e
        cases e
        exact Or.inr (d.tn_rng ht).2
  have hx : BG g → GX g → GX g' := fun _ hx => gx_sub hbo (fun x y ⟨j, ej, hj⟩ => by
      obtain ⟨b, e⟩ := d.bwd ej
      obtain ⟨bd, pa, f⟩ := d.fin e ej
      rcases b with ⟨p, bd', fn⟩
      simp only [List.nil_eq_append_iff] at pa
      subst bd
      rw [pa.2] at e
      rcases f with ⟨-, -, f⟩ | ⟨z, t, -, ft, tt, f⟩
      · exact ⟨j, by rw [e]; simp only at f; rw [← f], hj⟩
      · simp only at ft f
        subst ft
        cases f
        exact ⟨t, e, tt.trans hj⟩) hasB hx
  refine ⟨Up.step u0 (Nat.le_refl _) d.drop hre (Nat.le_of_eq hbo.symm) hasB
    (fun o ho => d.get_other (by omega) (by omega) (by omega))
    (fun o h => Or.inl (by
      obtain ⟨b', e'⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨b, e⟩ := d.bwd e'
      unfold HasB; rw [e]; rfl))
    (fun o h => by unfold HasT at h ⊢; rw [d.tags]; exact h)
    (fun o h => Or.inl (by unfold HasT at h ⊢; rw [d.tags] at h; exact h))
    (fun o _ ⟨b, e, nh⟩ => by
      obtain ⟨b', e'⟩ := d.fwd e
      rcases (d.fin e e').2.2 with ⟨-, -, f⟩ | ⟨y, t, -, ft, -⟩
      · exact ⟨b', e', by rw [f]; exact nh⟩
      · exact absurd ft (nh t))
    hg hx hin harg hrk (fun _ _ => hof), hbo, d.tags, hre, hasB, fun o a b c => d.get_other c a b, hin, hrk, hof,
    hg⟩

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
    {G0 : Gen Map} {g : σ} (W0 : UpW G0 π0 (HasGen.gen g) π) (hd : (HasGen.gen g).drop = false) (hf : Below (HasGen.gen g)) (hx : BGX (HasGen.gen g)) {l0 l1 : Lazy S} {o0 o1 tgt : Nat}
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
  refine Ret.bind (hr π (CGoalL.next l1 (jmp0 o1)) (rid :: region) ga (by rw [e]; exact hd) (by rw [e]; exact hf) (by rw [e]; exact hx)
    (show NOK π (HasGen.gen ga) ⟨_, _⟩ by rw [e]; exact ⟨rfl, h1.hasB, L1, ntat_untag L1 nu1⟩) qa) fun nex1 g1 p1 => ?_
  obtain ⟨π1, w1, d1, n1, q1, -⟩ := p1
  rw [e] at w1
  refine Ret.bind (hlf (getCond_ret (HasGen.gen g1))) fun cW gb e' => ?_
  have qb : HasGen.ok Δ gb := OkUp.up e'.2 q1 (FrOff.of_eq e'.1.1) (by fbany)
  have eW : cW = (HasGen.gen g1).cond := e'.1.2
  have e' : HasGen.gen gb = HasGen.gen g1 := e'.1.1
  refine Ret.bind (hq π1 (CGoalL.next l0 (jmp0 o0)) (rid :: region) gb (by rw [e']; exact d1)
    (by rw [e']; exact w1.1.below hf) (by rw [e']; exact w1.1.bgx hx)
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
    {g : σ} (hd : (HasGen.gen g).drop = false) (hf : Below (HasGen.gen g)) (hx : BGX (HasGen.gen g)) (hn : NOK π (HasGen.gen g) ⟨laz, th⟩)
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
  refine branchesT hlf (π := π) hq hr (UpW.of_up u04 π) (u4.drop.trans d3) (u04.below hf) (u04.bgx hx)
    (lok_ofSure (k0.mono (by omega)))
    (lok_ofSure (k1.mono (by omega))) (hop4 ht0) (hop4 ht1) (u4.blocks _ hbt) (nt4 _ (by omega))
    (nt4 _ (Nat.le_refl _)) (nt4 _ (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    rid region (fun yes nuh m0 m1 π5 g5 W d5 labY labN hπ M0 M1 q5 => ?_) q4
    ⟨Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
  exact (sixTailT hlf hfin hp hhp d5 (W.1.below hf) (W.1.bgx hx) labY labN hπ M0 M1 (HasGen.ok_mono q5 fun _ => Or.inl)).mono
    fun nex g' h => Post.trans0 W h

theorem hasT_congr {g g' : Gen Map} (h : g'.tags = g.tags) (o : Nat) : HasT g' o ↔ HasT g o := by
  unfold HasT; rw [h]

/-- **A step of `+fork`'s walk** (track M49): the mode stays, the counters do not fall, a tag stays, a good label
keeps a block with no parameter that ends in a `%hop`, and the pairs below the old label counter are kept. -/
structure TK (g : Gen Map) (π : Nat → Nat) (g' : Gen Map) (π' : Nat → Nat) : Prop where
  drop : g'.drop = g.drop
  re : g.re ≤ g'.re
  bo : g.bo ≤ g'.bo
  tags : ∀ o, HasT g o → HasT g' o
  hop : ∀ o, Lab g o → HopB g' o
  agree : ∀ o, o < g.bo → π' o = π o

section TKs
variable {g g1 g2 g' : Gen Map} {π π1 π2 π' : Nat → Nat}

theorem TK.lab (w : TK g π g' π') {o : Nat} (h : Lab g o) : Lab g' o :=
  ⟨(w.hop o h).hasB, w.tags o h.2.1, Nat.lt_of_lt_of_le h.2.2.1 w.bo, w.hop o h⟩

theorem TK.trans (a : TK g π g1 π1) (b : TK g1 π1 g2 π2) : TK g π g2 π2 :=
  ⟨b.drop.trans a.drop, Nat.le_trans a.re b.re, Nat.le_trans a.bo b.bo, fun o h => b.tags o (a.tags o h),
    fun o h => b.hop o (a.lab h), fun o h => (b.agree o (Nat.lt_of_lt_of_le h a.bo)).trans (a.agree o h)⟩

/-- A step that writes no block and no tag. -/
theorem TK.same (π : Nat → Nat) (hd : g'.drop = g.drop) (hr : g.re ≤ g'.re) (hb : g.bo ≤ g'.bo)
    (bl : g'.blocks = g.blocks) (tg : g'.tags = g.tags) : TK g π g' π :=
  ⟨hd, hr, hb, fun o h => by unfold HasT; rw [tg]; exact h, fun o h => by unfold HopB; rw [bl]; exact h.2.2.2,
    fun _ _ => rfl⟩

theorem LOK.tk {l : Lazy S} (h : LOK π g l) (w : TK g π g' π') : LOK π' g' l :=
  LWf.mono (fun s hs => hs.mono w.re) (fun _ => w.lab) (fun o ho => w.agree o ho.2.2.1) l h

theorem FWf.tk {f : List (ForkE S)} (h : FWf (SOK g.re) (Lab g) π f) (w : TK g π g' π') :
    FWf (SOK g'.re) (Lab g') π' f :=
  FWf.mono (fun s hs => hs.mono w.re) (fun _ => w.lab) (fun o ho => w.agree o ho.2.2.1) f h

theorem BWf.tk {b : List (Nat × Lazy S)} (h : BWf (SOK g.re) (Lab g) π b) (w : TK g π g' π') :
    BWf (SOK g'.re) (Lab g') π' b :=
  BWf.mono (fun s hs => hs.mono w.re) (fun _ => w.lab) (fun o ho => w.agree o ho.2.2.1) b h

end TKs

theorem oo_tk (g : Gen Map) (π : Nat → Nat) : Ret (oo : CM Map Nat) g fun o g' =>
    o = g.bo ∧ TK g π g' π ∧ g'.bo = g.bo + 1 ∧ g'.tags = g.tags :=
  ⟨_, _, rfl, rfl, TK.same π rfl (Nat.le_refl _) (Nat.le_succ _) rfl rfl, rfl, rfl⟩

theorem copyTag_tk {g : Gen Map} (hd : g.drop = false) {frm : Nat} (hf : HasT g frm) (tos : List Nat)
    (π : Nat → Nat) : Ret (copyTag frm tos : CM Map Unit) g fun _ g' =>
      TK g π g' π ∧ g'.bo = g.bo ∧ ∀ o, HasT g' o ↔ HasT g o ∨ o ∈ tos := by
  obtain ⟨t, et⟩ := Option.isSome_iff_exists.mp hf
  have T : ∀ o, HasT { g with tags := tos.foldl (fun m o => HoonMap.put m o t) g.tags } o ↔ HasT g o ∨ o ∈ tos :=
    fun o => by unfold HasT; rw [FkSp.get_foldl_put]; by_cases h : o ∈ tos <;> simp [h]
  exact ⟨(), { g with tags := tos.foldl (fun m o => HoonMap.put m o t) g.tags }, by simp [copyTag, hd, et],
    ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun o h => (T o).2 (Or.inl h), fun o h => h.2.2.2, fun _ _ => rfl⟩, rfl, T⟩

theorem emit_tk (b : Blob) {g : Gen Map} (hd : g.drop = false) (π : Nat → Nat) :
    Ret (emit b : CM Map Nat) g fun o g' => o = g.bo ∧ TK g π g' π ∧ g'.bo = g.bo + 1 ∧ g'.tags = g.tags :=
  ⟨_, _, emit_apply b g, rfl, ⟨rfl, Nat.le_refl _, Nat.le_succ _, fun _ h => h, fun o h => by
    obtain ⟨c, e, hc⟩ := h.2.2.2
    exact ⟨c, by simp [Gen.emitted, hd, HoonMap.get_put, Nat.ne_of_lt h.2.2.1, e], hc⟩, fun _ _ => rfl⟩, rfl, rfl⟩

theorem emir_tk {g : Gen Map} (hd : g.drop = false) (o : Nat) {b : Blob} (hb : b.par = [] ∧ ∃ t, b.fin = Termin.hop t)
    (π : Nat → Nat) : Ret (emir o b : CM Map Unit) g fun _ g' =>
      TK g π g' π ∧ g'.bo = g.bo ∧ g'.tags = g.tags ∧ HopB g' o ∧
        ∀ x, x ≠ o → HoonMap.get g'.blocks x = HoonMap.get g.blocks x := by
  refine ⟨(), { g with blocks := HoonMap.put g.blocks o b }, by simp [emir, hd], ⟨rfl, Nat.le_refl _, Nat.le_refl _,
    fun _ h => h, fun x h => ?_, fun _ _ => rfl⟩, rfl, rfl, ⟨b, by simp [HoonMap.get_put], hb⟩,
    fun x hx => by simp [HoonMap.get_put, hx]⟩
  by_cases hx : x = o
  · subst hx; exact ⟨b, by simp [HoonMap.get_put], hb⟩
  · obtain ⟨c, ec, hc⟩ := h.2.2.2
    exact ⟨c, by simp [HoonMap.get_put, hx, ec], hc⟩

theorem proxy_tk {g : Gen Map} (hd : g.drop = false) {o : Nat} (ht : HasT g o) (r : Nat) (π : Nat → Nat) :
    Ret (proxy r o : CM Map Nat) g fun _ g' => TK g π g' π ∧ g'.bo = g.bo ∧ g'.tags = g.tags := by
  obtain ⟨t, et⟩ := Option.isSome_iff_exists.mp ht
  exact ⟨g.re, { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, t) }, by simp [proxy, hd, et],
    TK.same π rfl (Nat.le_succ _) (Nat.le_refl _) rfl rfl, rfl, rfl⟩

theorem insertHop_tk {g : Gen Map} (hd : g.drop = false) {a : Nat} (ha : HopB g a) (o1 o2 : Nat) (π : Nat → Nat) :
    Ret (insertHop a o1 o2 : CM Map Unit) g fun _ g' => TK g π g' π ∧ g'.bo = g.bo ∧ g'.tags = g.tags := by
  obtain ⟨b, e, hp, t, hf⟩ := ha
  refine ⟨(), { g with blocks := (HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
    { b with body := [], fin := Termin.hop ⟨[], o1⟩ }) }, by simp [insertHop, hd, e, hf, hp],
    ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun _ h => h, fun o h => ?_, fun _ _ => rfl⟩, rfl, rfl⟩
  unfold HopB
  simp only [HoonMap.get_put]
  split
  · exact ⟨_, rfl, hp, _, rfl⟩
  · split
    · exact ⟨_, rfl, rfl, _, hf⟩
    · exact h.2.2.2

theorem forkSure_tk {g : Gen Map} (hd : g.drop = false) {sur : Sure S} (hl : LokOK sur) (o o0 o1 : Nat)
    (π : Nat → Nat) : Ret (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g fun p g' =>
      TK g π g' π ∧ SOK g'.re p.1 ∧ SOK g'.re p.2 ∧ g'.bo = g.bo + 1 ∧ g'.tags = g.tags ∧ HopB g' o0 ∧
        HopB g' o1 := by
  unfold forkSure
  refine Ret.bind (Q := fun p g' => TK g π g' π ∧ NB g'.re p.1 ∧ NB g'.re p.2 ∧ g'.bo = g.bo + 1 ∧
    g'.tags = g.tags ∧ HopB g' o0 ∧ HopB g' o1) ?_ fun x g' h => ?_
  · unfold forkNeed
    refine Ret.bind (forkNeedGo_ret sur.ned g) fun x g1 h1 => ?_
    obtain ⟨m0, m1⟩ := x
    obtain ⟨⟨k, rfl, hk⟩, nb0, nb1, -, -⟩ := h1
    refine Ret.bind (emit_tk (g := { g with re := k }) _ hd π) fun barg g2 h2 => ?_
    obtain ⟨rfl, w2, bo2, t2⟩ := h2
    refine Ret.bind (emir_tk (w2.drop.trans hd) o0 ⟨rfl, _, rfl⟩ π) fun _ g3 h3 => ?_
    obtain ⟨w3, bo3, t3, hb3, -⟩ := h3
    refine Ret.bind (emir_tk ((w2.trans w3).drop.trans hd) o1 ⟨rfl, _, rfl⟩ π) fun _ g4 h4 => ?_
    obtain ⟨w4, bo4, t4, hb4, n4⟩ := h4
    have w := ((TK.same (g := g) (g' := { g with re := k }) π rfl hk (Nat.le_refl _) rfl rfl).trans w2).trans (w3.trans w4)
    have r24 := (w2.trans (w3.trans w4)).re
    refine Ret.pure ⟨w, nb0.mono r24, nb1.mono r24, by rw [bo4, bo3, bo2], by rw [t4, t3, t2], ?_, hb4⟩
    by_cases h : o0 = o1
    · subst h; exact hb4
    · obtain ⟨c, ec, hc⟩ := hb3
      exact ⟨c, by rw [n4 o0 h]; exact ec, hc⟩
  · obtain ⟨m0, m1⟩ := x
    exact Ret.pure ⟨h.1, ⟨hl, h.2.1⟩, ⟨hl, h.2.2.1⟩, h.2.2.2⟩

section Fork
variable (rc : Nat)

set_option maxRecDepth 4096 in
mutual
/-- **The loop of `+fork` returns** (track M49: the walk, on `TK`): two good needs (the new labels in pairs by a
`π'` that keeps `π` below the old counter); new tags only past the join at `g.bo`; a tagged kid `o0`, `o1` keeps a
block with no parameter that ends in a `%hop`.  What the run does to the blocks is read off its exact spec
(`forkL_ret`). -/
theorem forkLoop_tk : ∀ (l : Lazy S) (o o0 o1 : Nat) (π : Nat → Nat) (g : Gen Map), g.drop = false →
    o0 < g.bo → o1 < g.bo → LOK π g l →
    Ret (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) g fun p g' =>
      ∃ π', TK g π g' π' ∧ LOK π' g' p.1 ∧ LOK π' g' p.2 ∧ (∀ x, HasT g' x → HasT g x ∨ g.bo < x) ∧
        (HasT g o0 → HopB g' o0) ∧ (HasT g o1 → HopB g' o1)
  | mk sur fk bd, o, o0, o1, π, g, hd, l0, l1, hl => by
    have hl' := (lwf_mk _ _ _).mp hl
    unfold forkLoop
    refine Ret.bind (forkSure_tk hd hl'.1.1 o o0 o1 π) fun x g1 h1 => ?_
    obtain ⟨s0, s1⟩ := x
    obtain ⟨w1, k0, k1, bo1, t1, hb0, hb1⟩ := h1
    refine Ret.bind (forkForks_tk fk π g1 (w1.drop.trans hd) (hl'.2.1.tk w1)) fun x g2 h2 => ?_
    obtain ⟨f0, f1⟩ := x
    obtain ⟨π2, w2, F0, F1, T2⟩ := h2
    refine Ret.bind (forkBonds_tk bd π2 g2 ((w1.trans w2).drop.trans hd) (hl'.2.2.tk (w1.trans w2)))
      fun x g3 h3 => ?_
    obtain ⟨b0, b1⟩ := x
    obtain ⟨π3, w3, V0, V1, T3⟩ := h3
    have w13 := w2.trans w3
    have tg : ∀ x, HasT g x → HasT g1 x := fun x h => by unfold HasT; rw [t1]; exact h
    refine Ret.pure ⟨π3, w1.trans w13, ?_, ?_, fun x h => ?_, fun h => w13.hop _ ⟨hb0.hasB, tg _ h, by omega, hb0⟩,
      fun h => w13.hop _ ⟨hb1.hasB, tg _ h, by omega, hb1⟩⟩
    · show LWf _ _ _ _
      rw [lwf_mk]
      exact ⟨k0.mono w13.re, F0.tk w3, V0⟩
    · show LWf _ _ _ _
      rw [lwf_mk]
      exact ⟨k1.mono w13.re, F1.tk w3, V1⟩
    · rcases T3 x h with h | h
      · rcases T2 x h with h | h
        · left; unfold HasT at h ⊢; rwa [t1] at h
        · right; omega
      · right; have := w2.bo; omega

/-- Its `spin-split` over the forks returns; new tags only from `g.bo` on. -/
theorem forkForks_tk : ∀ (fk : List (ForkE S)) (π : Nat → Nat) (g : Gen Map), g.drop = false →
    FWf (SOK g.re) (Lab g) π fk →
    Ret (forkForks rc fk : CM Map (List (ForkE S) × List (ForkE S))) g fun p g' =>
      ∃ π', TK g π g' π' ∧ FWf (SOK g'.re) (Lab g') π' p.1 ∧ FWf (SOK g'.re) (Lab g') π' p.2 ∧
        ∀ x, HasT g' x → HasT g x ∨ g.bo ≤ x
  | [], π, g, hd, _ => by
    unfold forkForks
    exact Ret.pure ⟨π, TK.same π rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl, by rw [FWf]; trivial,
      by rw [FWf]; trivial, fun _ h => Or.inl h⟩
  | ((oy, y), (on, n)) :: rest, π, g, hd, hw => by
    rw [FWf] at hw
    obtain ⟨⟨labY, labN, hπ⟩, Ly, Ln, Lr⟩ := hw
    unfold forkForks
    refine Ret.bind (oo_tk g π) fun a1 g1 h1 => ?_
    obtain ⟨rfl, w1, bo1, t1⟩ := h1
    refine Ret.bind (oo_tk g1 π) fun a2 g2 h2 => ?_
    obtain ⟨rfl, w2, bo2, t2⟩ := h2
    refine Ret.bind (oo_tk g2 π) fun a3 g3 h3 => ?_
    obtain ⟨rfl, w3, bo3, t3⟩ := h3
    refine Ret.bind (oo_tk g3 π) fun a4 g4 h4 => ?_
    obtain ⟨rfl, w4, bo4, t4⟩ := h4
    refine Ret.bind (oo_tk g4 π) fun a5 g5 h5 => ?_
    obtain ⟨rfl, w5, bo5, t5⟩ := h5
    refine Ret.bind (oo_tk g5 π) fun a6 g6 h6 => ?_
    obtain ⟨rfl, w6, bo6, t6⟩ := h6
    have w06 := ((((w1.trans w2).trans w3).trans w4).trans w5).trans w6
    have d6 : g6.drop = false := w06.drop.trans hd
    refine Ret.bind (copyTag_tk d6 (w06.tags _ labY.2.1) [g.bo, g1.bo] π) fun _ g7 h7 => ?_
    obtain ⟨w7, bo7, T7⟩ := h7
    refine Ret.bind (copyTag_tk (w7.drop.trans d6) ((w06.trans w7).tags _ labN.2.1) [g2.bo, g3.bo] π)
      fun _ g8 h8 => ?_
    obtain ⟨w8, bo8, T8⟩ := h8
    obtain ⟨π0, p0, p1, plt⟩ : ∃ π0 : Nat → Nat, π0 g.bo = g2.bo ∧ π0 g1.bo = g3.bo ∧ ∀ o, o < g.bo → π0 o = π o :=
      ⟨fun k => if k = g.bo then g2.bo else if k = g1.bo then g3.bo else π k, by simp,
        by simp [show g1.bo ≠ g.bo by omega], fun o ho => by simp [Nat.ne_of_lt ho, show o ≠ g1.bo by omega]⟩
    have w08 : TK g π g8 π0 := { (w06.trans w7).trans w8 with agree := plt }
    refine Ret.bind (forkLoop_tk y g4.bo g.bo g1.bo π0 g8 (w08.drop.trans hd) (by omega) (by omega) (LOK.tk Ly w08))
      fun x g9 h9 => ?_
    obtain ⟨ly0, ly1⟩ := x
    obtain ⟨π1, w9, Y0, Y1, T9, hy0, hy1⟩ := h9
    refine Ret.bind (forkLoop_tk n g5.bo g2.bo g3.bo π1 g9 ((w08.trans w9).drop.trans hd)
      (by have := w9.bo; omega) (by have := w9.bo; omega) (LOK.tk Ln (w08.trans w9))) fun x g10 h10 => ?_
    obtain ⟨ln0, ln1⟩ := x
    obtain ⟨π2, w10, N0, N1, T10, hn0, hn1⟩ := h10
    have w0_10 := (w08.trans w9).trans w10
    refine Ret.bind (proxy_tk (w0_10.drop.trans hd) (w0_10.tags _ labY.2.1) rc π2) fun _ g11 h11 => ?_
    obtain ⟨w11, bo11, t11⟩ := h11
    refine Ret.bind (proxy_tk ((w0_10.trans w11).drop.trans hd) ((w0_10.trans w11).tags _ labN.2.1) rc π2)
      fun _ g12 h12 => ?_
    obtain ⟨w12, bo12, t12⟩ := h12
    refine Ret.bind (emit_tk _ (((w0_10.trans w11).trans w12).drop.trans hd) π2) fun oi1y g13 h13 => ?_
    obtain ⟨rfl, w13, bo13, t13⟩ := h13
    refine Ret.bind (emit_tk _ ((((w0_10.trans w11).trans w12).trans w13).drop.trans hd) π2) fun oi1n g14 h14 => ?_
    obtain ⟨rfl, w14, bo14, t14⟩ := h14
    have w0_14 := (((w0_10.trans w11).trans w12).trans w13).trans w14
    refine Ret.bind (insertHop_tk (w0_14.drop.trans hd) (w0_14.lab labY).2.2.2 g12.bo g4.bo π2) fun _ g15 h15 => ?_
    obtain ⟨w15, bo15, t15⟩ := h15
    refine Ret.bind (insertHop_tk ((w0_14.trans w15).drop.trans hd) ((w0_14.trans w15).lab labN).2.2.2 g13.bo g5.bo
      π2) fun _ g16 h16 => ?_
    obtain ⟨w16, bo16, t16⟩ := h16
    have W16 := (w0_14.trans w15).trans w16
    refine Ret.bind (forkForks_tk rest π2 g16 (W16.drop.trans hd) (Lr.tk W16)) fun x g17 h17 => ?_
    obtain ⟨r0, r1⟩ := x
    obtain ⟨π3, w17, R0, R1, T17⟩ := h17
    have W10 : TK g10 π2 g17 π3 := ((((((w11.trans w12).trans w13).trans w14).trans w15).trans w16).trans w17)
    have W9 := w10.trans W10
    have e3 : ∀ o, o < g8.bo → π3 o = π0 o := (w9.trans W9).agree
    have tY : ∀ x, x ∈ [g.bo, g1.bo] → HasT g8 x := fun x hx => (T8 x).2 (Or.inl ((T7 x).2 (Or.inr hx)))
    have tN : ∀ x, x ∈ [g2.bo, g3.bo] → HasT g9 x := fun x hx => w9.tags x ((T8 x).2 (Or.inr hx))
    have lY : ∀ x, x ∈ [g.bo, g1.bo] → (HasT g8 x → HopB g9 x) → Lab g17 x := fun x hx h =>
      W9.lab ⟨(h (tY x hx)).hasB, w9.tags _ (tY x hx), by have := w9.bo; simp at hx; omega, h (tY x hx)⟩
    have lN : ∀ x, x ∈ [g2.bo, g3.bo] → (HasT g9 x → HopB g10 x) → Lab g17 x := fun x hx h =>
      W10.lab ⟨(h (tN x hx)).hasB, w10.tags _ (tN x hx), by have := w9.bo; have := w10.bo; simp at hx; omega,
        h (tN x hx)⟩
    refine Ret.pure ⟨π3, W16.trans w17, ?_, ?_, fun x h => ?_⟩
    · rw [FWf]
      exact ⟨⟨lY _ (by simp) hy0, lN _ (by simp) hn0, by rw [e3 g.bo (by omega), p0]⟩, Y0.tk W9, N0.tk W10, R0⟩
    · rw [FWf]
      exact ⟨⟨lY _ (by simp) hy1, lN _ (by simp) hn1, by rw [e3 g1.bo (by omega), p1]⟩, Y1.tk W9, N1.tk W10, R1⟩
    · rcases T17 x h with h | h
      · have h10 : HasT g10 x := by unfold HasT at h ⊢; rwa [t16, t15, t14, t13, t12, t11] at h
        rcases T10 x h10 with h | h
        · rcases T9 x h with h | h
          · rcases (T8 x).1 h with h | h
            · rcases (T7 x).1 h with h | h
              · left; unfold HasT at h ⊢; rwa [t6, t5, t4, t3, t2, t1] at h
              · right; simp at h; omega
            · right; simp at h; omega
          · right; omega
        · right; have := w9.bo; omega
      · right; have := W16.bo; omega

/-- Its `spin-split` over the bonds returns; new tags only from `g.bo` on. -/
theorem forkBonds_tk : ∀ (bd : List (Nat × Lazy S)) (π : Nat → Nat) (g : Gen Map), g.drop = false →
    BWf (SOK g.re) (Lab g) π bd →
    Ret (forkBonds rc bd : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) g fun p g' =>
      ∃ π', TK g π g' π' ∧ BWf (SOK g'.re) (Lab g') π' p.1 ∧ BWf (SOK g'.re) (Lab g') π' p.2 ∧
        ∀ x, HasT g' x → HasT g x ∨ g.bo ≤ x
  | [], π, g, hd, _ => by
    unfold forkBonds
    exact Ret.pure ⟨π, TK.same π rfl (Nat.le_refl _) (Nat.le_refl _) rfl rfl, by rw [BWf]; trivial,
      by rw [BWf]; trivial, fun _ h => Or.inl h⟩
  | (ob, lb) :: rest, π, g, hd, hw => by
    rw [BWf] at hw
    obtain ⟨labB, Lb, Lr⟩ := hw
    unfold forkBonds
    refine Ret.bind (oo_tk g π) fun a1 g1 h1 => ?_
    obtain ⟨rfl, w1, bo1, t1⟩ := h1
    refine Ret.bind (oo_tk g1 π) fun a2 g2 h2 => ?_
    obtain ⟨rfl, w2, bo2, t2⟩ := h2
    refine Ret.bind (oo_tk g2 π) fun a3 g3 h3 => ?_
    obtain ⟨rfl, w3, bo3, t3⟩ := h3
    have w03 := (w1.trans w2).trans w3
    refine Ret.bind (copyTag_tk (w03.drop.trans hd) (w03.tags _ labB.2.1) [g.bo, g1.bo] π) fun _ g4 h4 => ?_
    obtain ⟨w4, bo4, T4⟩ := h4
    have w04 := w03.trans w4
    refine Ret.bind (forkLoop_tk lb g2.bo g.bo g1.bo π g4 (w04.drop.trans hd) (by omega) (by omega) (LOK.tk Lb w04))
      fun x g5 h5 => ?_
    obtain ⟨l0, l1⟩ := x
    obtain ⟨π1, w5, Y0, Y1, T5, hy0, hy1⟩ := h5
    have w05 := w04.trans w5
    refine Ret.bind (proxy_tk (w05.drop.trans hd) (w05.tags _ labB.2.1) rc π1) fun _ g6 h6 => ?_
    obtain ⟨w6, bo6, t6⟩ := h6
    refine Ret.bind (emit_tk _ ((w05.trans w6).drop.trans hd) π1) fun oi1 g7 h7 => ?_
    obtain ⟨rfl, w7, bo7, t7⟩ := h7
    have w07 := (w05.trans w6).trans w7
    refine Ret.bind (insertHop_tk (w07.drop.trans hd) (w07.lab labB).2.2.2 g6.bo g2.bo π1) fun _ g8 h8 => ?_
    obtain ⟨w8, bo8, t8⟩ := h8
    have W8 := w07.trans w8
    refine Ret.bind (forkBonds_tk rest π1 g8 (W8.drop.trans hd) (Lr.tk W8)) fun x g9 h9 => ?_
    obtain ⟨r0, r1⟩ := x
    obtain ⟨π2, w9, R0, R1, T9⟩ := h9
    have W5 : TK g5 π1 g9 π2 := ((w6.trans w7).trans w8).trans w9
    have lB : ∀ x, x ∈ [g.bo, g1.bo] → (HasT g4 x → HopB g5 x) → Lab g9 x := fun x hx h =>
      W5.lab ⟨(h ((T4 x).2 (Or.inr hx))).hasB, w5.tags _ ((T4 x).2 (Or.inr hx)),
        by have := w5.bo; simp at hx; omega, h ((T4 x).2 (Or.inr hx))⟩
    refine Ret.pure ⟨π2, W8.trans w9, ?_, ?_, fun x h => ?_⟩
    · rw [BWf]
      exact ⟨lB _ (by simp) hy0, Y0.tk W5, R0⟩
    · rw [BWf]
      exact ⟨lB _ (by simp) hy1, Y1.tk W5, R1⟩
    · rcases T9 x h with h | h
      · have h5 : HasT g5 x := by unfold HasT at h ⊢; rwa [t8, t7, t6] at h
        rcases T5 x h5 with h | h
        · rcases (T4 x).1 h with h | h
          · left; unfold HasT at h ⊢; rwa [t3, t2, t1] at h
          · right; simp at h; omega
        · right; omega
      · right; have := W8.bo; omega
end

end Fork

/-! ## Phase F -/

/-- **`+fork` returns** two good goals: two untagged blocks that hop to one untagged block.  Track M49: the walk
`forkLoop_tk` gives the run and the good needs; every field of `Up` is read off the exact spec `forkLoop_specX`: a
label below `g.bo` keeps its block or, at an entry, is re-pointed by an empty hop to a `%brz` (`FkY.old`, `RkH`; so
`OLD`), the root's kids and join are `NodeX`, every later label an exact put with its rank (`PutX`, `RkR`). -/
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
  have B2 : g2.blocks = g.blocks := bl2.trans bl1
  have hth : nex.th.there < g.bo := hf _ (Or.inl hn.th)
  have nT : ∀ o, g.bo ≤ o → ¬ HasT g2 o := fun o ho => (below_fresh hf B2 (t2.trans t1) ho).2
  refine Ret.bind ((forkLoop_tk rc nex.laz nex.th.there g.bo g1.bo π g2 d2 (by omega) (by omega)
    (LOK.up hn.laz u02)).spec fun _ _ e => e) fun y g3 h3 => ?_
  obtain ⟨l0, l1⟩ := y
  obtain ⟨⟨π1, w3, L0, L1, T3, -, -⟩, e3⟩ := h3
  rw [bo1] at e3
  -- the exact spec of the loop against `g2` with the `bo` of `g`, from `F = g.bo + 3` on (as `rg_forkL`)
  have Lb : ∀ e ∈ entries nex.laz, Lab g e.1 := fun e he => ((lwf_nodes _ hn.laz).2 e he).1
  obtain ⟨g0, q0, S0, s0⟩ : ∃ g0 : Gen Map, g0.bo = g.bo ∧ Comp.Same g0 g2 ∧ g0.re = g2.re :=
    ⟨{ g2 with bo := g.bo }, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨ρ1, h1a, h1b⟩ : ∃ ρ1 : Nat → Nat, (∀ u, u < g.bo → ρ1 u = u) ∧ ∀ u, g.bo ≤ u → ρ1 u = nex.th.there :=
    ⟨fun u => if u < g.bo then u else nex.th.there, fun u hu => if_pos hu, fun u hu => if_neg (by omega)⟩
  have X0 := FkX.init rc (fun a => ∃ e ∈ entries nex.laz, e.1 = a) nex.th.there (g0 := g0)
    (fun u b e => by
      have e' : HoonMap.get g.blocks u = some b := by rw [← B2, S0.bl]; exact e
      rw [q0]; exact hf u (Or.inl (by unfold HasB; rw [e']; rfl))) fun u hu => h1a u (by omega)
  have X2 := (X0.same (g' := g2) (ρ' := ρ1) S0 (by omega) (by omega) fun _ _ => rfl).1
  obtain ⟨⟨⟨r3, b3, -, d3⟩, ⟨cp0, cp1⟩, -, -, -⟩, St⟩ := forkLoop_specX rc (fun a => ∃ e ∈ entries nex.laz, e.1 = a)
    nex.th.there g0 nex.laz nex.th.there g.bo (g.bo + 1) g2 g3 l0 l1 e3
  obtain ⟨ρ, X, Y, -, ⟨-, Q⟩, N⟩ := St d2 ρ1 (g.bo + 3) g2.blocks X2 (FkY.init X2.lab (by omega))
    (fun e he => ⟨⟨e, he, rfl⟩, by rw [q0]; exact (Lb e he).2.2.1⟩) (Or.inl (by omega)) (by omega) (by omega)
    (by omega) (by omega) (by omega) (nob_get (below_fresh hf B2 (t2.trans t1) (Nat.le_refl _)).1)
    (nob_get (below_fresh hf B2 (t2.trans t1) (by omega)).1)
    (by rw [h1b _ (Nat.le_refl _), h1a _ hth]) (by rw [h1b _ (by omega), h1a _ hth]) (Or.inr (by omega)) (by omega)
  obtain ⟨ψ, -, -, H, P⟩ := Q (fun _ => 0) fun a c v _ _ hne _ _ => absurd rfl hne
  rw [B2] at H P
  -- an old label keeps its block, or (an entry, tagged) is re-pointed by an empty hop to a new `%brz`
  have OLD : ∀ x, x < g.bo → HoonMap.get g3.blocks x = HoonMap.get g.blocks x ∨
      ∃ b0 jt v, HoonMap.get g.blocks x = some b0 ∧ b0.fin = Termin.hop jt ∧
        HoonMap.get g3.blocks x = some { b0 with body := [], fin := Termin.hop (jmp0 v) } ∧
        HoonMap.get g3.blocks x ≠ HoonMap.get g.blocks x ∧ g2.bo + 1 ≤ v ∧ v < g3.bo ∧ ρ v = x ∧ HasT g x ∧
        NotHop g3.blocks v := fun x hx => by
    by_cases hne : HoonMap.get g3.blocks x = HoonMap.get g.blocks x
    · exact Or.inl hne
    rcases Y.old x (by omega) with e | ⟨b0, jt, v, e0, f0, e2, f1, f2, f3⟩
    · rw [B2] at e; exact absurd e hne
    rcases X.old x (by omega) with e' | ⟨⟨e, he, ex⟩, -⟩
    · rw [← S0.bl, B2] at e'; exact absurd e' hne
    obtain ⟨-, c', s2, -, s3⟩ := H x _ v (by omega) e2 hne rfl f1
    rw [B2] at e0
    exact Or.inr ⟨b0, jt, v, e0, f0, e2, hne, by omega, f2, f3, ex ▸ (Lb e he).2.1, c', s2, s3⟩
  have FU : ∀ o, g.bo ≤ o → o < g3.bo → HasB g3 o := fun o h1 h2 => by
    have : o = g.bo ∨ o = g.bo + 1 ∨ o = g2.bo ∨ g2.bo + 1 ≤ o := by omega
    rcases this with rfl | rfl | rfl | h3
    · unfold HasB; rw [N.kid0]; rfl
    · unfold HasB; rw [N.kid1]; rfl
    · unfold HasB; rw [N.join]; rfl
    · obtain ⟨b, e, -⟩ := P o h3 h2; unfold HasB; rw [e]; rfl
  have BL : ∀ o, HasB g o → HasB g3 o := fun o h => by
    rcases OLD o (hf o (Or.inl h)) with e | ⟨b0, jt, v, -, -, e, -⟩
    · unfold HasB at h ⊢; rw [e]; exact h
    · unfold HasB; rw [e]; rfl
  -- the parameters of an old target, and the jumps of an old block
  have PO : BG g → ∀ t c, HoonMap.get g.blocks t = some c → ∃ c', HoonMap.get g3.blocks t = some c' ∧
      c'.par = c.par := fun hbg t c e => by
    rcases OLD t (hbg.blk t c e).2.1 with e' | ⟨b0, jt, v, e0, -, e2, -⟩
    · exact ⟨c, by rw [e', e], rfl⟩
    · rw [e] at e0; cases e0; exact ⟨_, e2, rfl⟩
  have OJ : BG g → ∀ t c j, HoonMap.get g.blocks t = some c → j ∈ finTs c.fin →
      1 ≤ j.there ∧ j.there < g3.bo ∧ (j.args ≠ [] → ∃ b', HoonMap.get g3.blocks j.there = some b' ∧ b'.par ≠ []) :=
    fun hbg t c j e hj => by
      obtain ⟨a1, a2, a3⟩ := (hbg.blk t c e).2.2.2 j hj
      refine ⟨a1, by omega, fun ha => ?_⟩
      obtain ⟨b', e', p'⟩ := a3 ha
      obtain ⟨c', e'', p''⟩ := PO hbg _ _ e'
      exact ⟨c', e'', by rw [p'']; exact p'⟩
  have LJ : ∀ (j : Jmp) (c : Blob), HoonMap.get g3.blocks j.there = some c → j.args.length = c.par.length →
      j.args ≠ [] → ∃ b', HoonMap.get g3.blocks j.there = some b' ∧ b'.par ≠ [] :=
    fun j c e l ha => ⟨c, e, fun hp => ha (List.length_eq_zero_iff.mp (by rw [l, hp]; rfl))⟩
  have GR : BG g → BG g3 := fun hbg => by
    refine ⟨by omega, fun o b e => ?_⟩
    have lo := X.lab o b e
    rcases Nat.lt_or_ge o g.bo with h | h
    · rcases OLD o h with e' | ⟨b0, jt, v, e0, -, e2, -, f1, f2, -⟩
      · rw [e'] at e
        exact ⟨(hbg.blk o b e).1, lo, (hbg.blk o b e).2.2.1, fun j hj => OJ hbg o b j e hj⟩
      · rw [e2] at e; cases e
        refine ⟨(hbg.blk o b0 e0).1, lo, rfl, fun j hj => ?_⟩
        simp only [finTs, finJumps, List.mem_singleton] at hj; subst hj
        exact ⟨by show 1 ≤ v; omega, f2, fun h => absurd rfl h⟩
    refine ⟨by have := hbg.bo; omega, lo, ?_⟩
    have KB : ∀ l : Lazy S, LCopy nex.laz l →
        BlkG g3 ⟨[], [], Termin.hop ⟨(flattenNeed l.sure.ned).map some, g2.bo⟩⟩ := fun l cp => ⟨rfl, fun j hj => by
      simp only [finTs, finJumps, List.mem_singleton] at hj; subst hj
      exact ⟨by show 1 ≤ g2.bo; have := hbg.bo; omega, by show g2.bo < g3.bo; omega,
        LJ _ _ N.join (by simp only [List.length_map]; exact (LCopy.ned cp).length)⟩⟩
    have : o = g.bo ∨ o = g.bo + 1 ∨ o = g2.bo ∨ g2.bo + 1 ≤ o := by omega
    rcases this with rfl | rfl | rfl | h3
    · rw [N.kid0] at e; cases e; exact KB _ cp0
    · rw [N.kid1] at e; cases e; exact KB _ cp1
    · rw [N.join] at e; cases e
      refine ⟨rfl, fun j hj => ?_⟩
      simp only [finTs, finJumps, List.mem_singleton] at hj; subst hj
      obtain ⟨c, ec⟩ := Option.isSome_iff_exists.mp hn.th
      exact ⟨(hbg.blk _ c ec).1, by show nex.th.there < g3.bo; omega, fun h => absurd rfl h⟩
    · obtain ⟨b', e', R⟩ := P o h3 lo
      rw [e] at e'; cases e'
      have fin : isLti b.fin = false ∧ ∀ j ∈ finTs b.fin, j ∈ finJumps b.fin := by
        rcases Y.new o b (by omega) e with ⟨_, _, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, rfl, -⟩ |
          ⟨_, rfl, -⟩ | ⟨c, _, rfl, -, h2⟩
        · exact ⟨rfl, fun j hj => hj⟩
        · exact ⟨rfl, fun j hj => hj⟩
        · exact ⟨rfl, fun j hj => hj⟩
        · exact ⟨rfl, fun j hj => hj⟩
        · exact ⟨by show isLti c.fin = false; rw [h2]; rfl, fun j hj => by
            simpa [h2, finTs, finJumps] using hj⟩
      refine ⟨fin.1, fun j hj => ?_⟩
      rcases R j (fin.2 j hj) with ⟨h1, -, c, e'', l⟩ | ⟨c, hc, hcf⟩
      · exact ⟨by omega, X.lab _ _ e'', LJ j c e'' l⟩
      · exact OJ hbg _ c j hc (by rw [hcf]; simp [finTs, finJumps])
  -- the chains of passed blocks end: the old by the old chains (a re-pointed one hops to a `%brz`), the
  -- made ones by the rank, the join to an old label, the kids to the join
  have CE : BG g → ChainsEnd g.blocks → ChainsEnd g3.blocks := fun hbg he => by
    have A : ∀ x, x < g.bo → Acc (fun t o => Byp g3.blocks o t) x := fun x => by
      induction (he x) with
      | intro x _ ih =>
        intro hx
        refine Acc.intro x fun t ht => ?_
        rcases OLD x hx with e | ⟨b0, jt, v, -, -, e2, -, -, -, -, -, ⟨c, ec, nc⟩⟩
        · have hb := byp_congr e ht
          exact ih t hb (Nat.lt_of_not_le fun h => hbg.noin h x hb)
        · have ev := byp_tgt ht e2
          change v = t at ev
          subst ev
          exact Acc.intro _ fun s hs => absurd hs (NotHop.not_byp ⟨c, ec, nc⟩)
    have AN : ∀ n x, ψ x < n → g2.bo + 1 ≤ x → Acc (fun t o => Byp g3.blocks o t) x := by
      intro n
      induction n with
      | zero => intro x h _; omega
      | succ n ih =>
        intro x hψ hx
        refine Acc.intro x fun t ⟨j, ej, hj⟩ => ?_
        obtain ⟨b, eb, R⟩ := P x hx (X.lab x _ ej)
        rw [ej] at eb; cases eb
        subst hj
        rcases R j (by simp [finJumps]) with ⟨h1, h2, -⟩ | ⟨c, hc, hcf⟩
        · exact ih _ (by omega) (by omega)
        · exact A _ ((hbg.blk _ c hc).2.2.2 j (by rw [hcf]; simp [finTs, finJumps])).2.1
    have AJ : Acc (fun t o => Byp g3.blocks o t) g2.bo := Acc.intro _ fun t ht => by
      have e := byp_tgt ht N.join
      change nex.th.there = t at e
      subst e; exact A _ hth
    intro x
    by_cases h1 : x < g.bo
    · exact A x h1
    by_cases h2 : x = g2.bo
    · subst h2; exact AJ
    by_cases h3 : g2.bo + 1 ≤ x
    · exact AN _ x (Nat.lt_succ_self _) h3
    refine Acc.intro x fun t ht => ?_
    have : x = g.bo ∨ x = g.bo + 1 := by omega
    rcases this with rfl | rfl
    · have e := byp_tgt ht N.kid0
      change g2.bo = t at e
      subst e; exact AJ
    · have e := byp_tgt ht N.kid1
      change g2.bo = t at e
      subst e; exact AJ
  -- the arguments: the kids pass their copies' registers, a made block those of a returned tree or an old hop
  have ARG : ArgC g → ArgC g3 := fun hA => by
    obtain ⟨A1, A2⟩ := u02.arg hA
    have hr : g2.re ≤ g3.re := by omega
    have NR : ∀ s : Sure S, SOK g3.re s → ∀ r ∈ flattenNeed s.ned, r < g3.re :=
      fun s hs r h => hs.2 r ((mem_flatten _ r).mp h)
    refine ⟨fun y b j r e hj hr' => ?_, fun k v e => ?_⟩
    · rcases Nat.lt_or_ge y g.bo with h | h
      · rcases OLD y h with e' | ⟨b0, jt, v, -, -, e2, -⟩
        · rw [e', ← B2] at e; exact Nat.lt_of_lt_of_le (A1 y b j r e hj hr') hr
        · rw [e2] at e; cases e
          simp only [finJumps, List.mem_singleton] at hj; subst hj; cases hr'
      have KA : ∀ l : Lazy S, LOK π1 g3 l → j ∈ finJumps (Termin.hop ⟨(flattenNeed l.sure.ned).map some, g2.bo⟩) →
          r < g3.re := fun l L hj => by
        simp only [finJumps, List.mem_singleton] at hj; subst hj
        obtain ⟨a, ha, ea⟩ := List.mem_map.mp hr'; cases ea; exact NR _ (lwf_nodes _ L).1 _ ha
      have : y = g.bo ∨ y = g.bo + 1 ∨ y = g2.bo ∨ g2.bo + 1 ≤ y := by have := X.lab y b e; omega
      rcases this with rfl | rfl | rfl | h3
      · rw [N.kid0] at e; cases e; exact KA _ L0 hj
      · rw [N.kid1] at e; cases e; exact KA _ L1 hj
      · rw [N.join] at e; cases e
        simp only [finJumps, List.mem_singleton] at hj; subst hj; cases hr'
      · obtain ⟨b', e', M⟩ := N.made y h3 (X.lab y b e)
        rw [e] at e'; cases e'
        rcases M.2 j hj r hr' with ⟨e1, he1, -, hm⟩ | ⟨c, hc, hcf⟩
        · rcases List.mem_append.mp he1 with he1 | he1
          · exact NR _ ((lwf_nodes _ L0).2 e1 he1).2 r hm
          · exact NR _ ((lwf_nodes _ L1).2 e1 he1).2 r hm
        · exact Nat.lt_of_lt_of_le (A1 _ c j r hc (by rw [hcf]; simp [finJumps]) hr') hr
    · rcases X.cond k with e' | ⟨-, -, a, t, -, -, e'⟩
      · rw [e', ← S0.cd] at e; exact Nat.lt_of_lt_of_le (A2 k v e) hr
      · rw [e'] at e; cases e; exact Nat.lt_of_lt_of_le hrc (by have := u02.re; omega)
  -- a made label owned by an old `x` reaches the targets of `x`'s old hop, through made labels
  have RV : ∀ n v x b0 jt, ψ v < n → g2.bo + 1 ≤ v → v < g3.bo → ρ v = x → HoonMap.get g.blocks x = some b0 →
      b0.fin = Termin.hop jt → ∀ L z, L ≤ g2.bo + 1 → RSince g3 L jt.there z → RSince g3 L v z := by
    intro n
    induction n with
    | zero => intro v _ _ _ h; omega
    | succ n ih =>
      intro v x b0 jt hψ h1 h2 hρ e0 f0 L z hL p
      obtain ⟨b, eb, R⟩ := P v h1 h2
      obtain ⟨j, hj⟩ : ∃ j, j ∈ finJumps b.fin := by
        rcases Y.new v b (by omega) eb with ⟨_, t, rfl, -⟩ | ⟨_, n', j', _, -, rfl, -⟩ | ⟨p, k0, k1, rfl, -⟩ |
          ⟨w, rfl, -⟩ | ⟨c, jt', rfl, -, h⟩
        · exact ⟨jmp0 t, by simp [finJumps]⟩
        · exact ⟨⟨(flattenNeed n').map some, j'⟩, by simp [finJumps]⟩
        · exact ⟨jmp0 k0, by simp [finJumps]⟩
        · exact ⟨jmp0 w, by simp [finJumps]⟩
        · exact ⟨jt', by simp [h, finJumps]⟩
      have dir : (∃ c, HoonMap.get g.blocks (ρ v) = some c ∧ c.fin = Termin.hop j) → RSince g3 L v z :=
        fun ⟨c, hc, hcf⟩ => by
          rw [hρ, e0] at hc; cases hc; rw [f0] at hcf; cases hcf
          exact RSince.step (by omega) h2 eb hj p
      rcases R j hj with ⟨r1, r2, -⟩ | h
      · rcases (Y.new v b (by omega) eb).jumps hj with ⟨-, r4, r5⟩ | h
        · exact RSince.step (by omega) h2 eb hj (ih _ x b0 jt (by omega) (by omega) r4 (by rw [r5, hρ]) e0 f0 L z hL p)
        · rw [B2] at h; exact dir h
      · exact dir h
  have RK : ReachK g g3 := fun L x z p => by
    induction p with
    | refl x => exact RSince.refl x
    | step hL hx hb hj _ ih =>
      rcases OLD _ hx with e | ⟨b0, jt, v, e0, f0, e2, -, f1, f2, f3, -⟩
      · exact RSince.step hL (by omega) (by rw [e]; exact hb) hj ih
      · rw [e0] at hb; cases hb
        rw [f0] at hj; simp only [finJumps, List.mem_singleton] at hj; subst hj
        exact RSince.step (j := jmp0 v) hL (by omega) e2 (by simp [finJumps])
          (RV _ v _ _ _ (Nat.lt_succ_self _) f1 f2 f3 e0 f0 L _ (by omega) ih)
  have U : Up g g3 := ⟨d3.trans u02.drop, by have := u02.re; omega, by omega, BL,
    fun o h => w3.tags o (u02.tags o h),
    fun o h => Or.inr (by obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp h; exact X.lab o b e),
    fun o h => by
      rcases X.tags o with e | ⟨h1, h2, -⟩
      · left; unfold HasT at h ⊢; rwa [e, ← S0.tg, t2, t1] at h
      · exact Or.inr ⟨h2, Or.inl (by omega)⟩,
    fun o lo ht hb => w3.hop o (Lab.up (⟨hb.hasB, ht, lo, hb⟩ : Lab g o) u02),
    fun o lo nt t ht => by
      rcases OLD o lo with e | ⟨b0, jt, v, -, -, -, -, -, -, -, h, -⟩
      · obtain ⟨b, eb, j, f, hj⟩ := ht; exact ⟨b, by rw [e]; exact eb, j, f, hj⟩
      · exact absurd h nt,
    fun o lo ⟨b, eb, nb⟩ => by
      rcases OLD o lo with e | ⟨b0, jt, v, e0, f0, -⟩
      · exact ⟨b, by rw [e]; exact eb, nb⟩
      · rw [eb] at e0; cases e0; exact absurd f0 (nb jt),
    fun x y lo _ hb => by
      rcases OLD x lo with e | ⟨b0, jt, v, -, -, e2, -, -, f2, -, -, nh⟩
      · exact Or.inl (byp_congr e hb)
      · have ev := byp_tgt hb e2
        change v = y at ev
        subst ev; exact Or.inr ⟨f2, nh⟩,
    GR,
    fun hbg hx => ⟨fun o o1 lo => by
      rcases Nat.lt_or_ge o g.bo with h | h
      · exact BL o (hx.1 o o1 h)
      · exact FU o h lo, CE hbg hx.2⟩,
    fun x b lo nt e => by
      rcases OLD x lo with e' | ⟨b0, jt, v, -, -, -, -, -, -, -, h, -⟩
      · exact ⟨b, [], by rw [e']; exact e, rfl, rfl, rfl⟩
      · exact absurd h nt,
    fun x ⟨k, b, hk, e, j, hj, hx⟩ => by
      rcases OLD k hk with e' | ⟨b0, jt, v, e0, -, e2, hne, -⟩
      · exact ⟨k, b, by omega, by rw [e']; exact e, j, hj, hx⟩
      · rw [e] at e0; cases e0
        obtain ⟨w, -, w2, -, w4⟩ := X.site k b (by omega) (by rw [← S0.bl, B2]; exact e)
          fun h => hne (by rw [h, e])
        exact ⟨w, _, w2, w4, j, hj, hx⟩,
    ARG, RK,
    fun _ hbg => by
      obtain ⟨T3', -, -, S⟩ := sr_forkL e3 B2 (by omega) hbg.tb d2 (fun e he => (Lb e he).2.2.1) hth
      exact oldF_of_simR S (fun u h => h.1) T3' (by omega) BL FU⟩
  have nT3 : ∀ o, g.bo ≤ o → o ≤ g2.bo → ¬ HasT g3 o := fun o h1 h2 h =>
    (T3 o h).elim (nT o h1) (by omega)
  exact Ret.pure ⟨π1, l0, l1, g.bo, g1.bo, g2.bo, rfl, ⟨U, fun o ho => w3.agree o (by omega)⟩, d3.trans d2, L0, L1,
    ⟨_, N.kid0, _, rfl, rfl⟩, by rw [bo1]; exact ⟨_, N.kid1, _, rfl, rfl⟩, FU _ (by omega) (by omega),
    nT3 _ (by omega) (Nat.le_refl _), nT3 _ (Nat.le_refl _) (by omega), nT3 _ (by omega) (by omega),
    by omega, by omega, by omega, by omega, by omega, by omega, Nat.le_refl _, by omega, by omega⟩

/-- **Phase F of `%6` under `%next`**: `+fork`, the branches, `+sect`, the test into the branch
block.  Over a lift and `+lazy-shut` (track W11: `CM` and `CMS`). -/
theorem sixForkT {σ : Type} [HasGen σ Map] {lf : ∀ {α : Type}, CM Map α → StateT σ Option α} (hlf : LiftRet lf)
    {shut : Nat → Lazy S → StateT σ Option (Lazy S)} (hshut : ShutRet shut) {cod : Bell → Option Bool}
    {rp rq rr : CGoalL S → List Nat → StateT σ Option (NextL S)} (hp : RunT rp) (hq : RunT rq) (hr : RunT rr)
    {p : Nomm} (hhp : (hinted cod p).isSome = true) {π : Nat → Nat} {laz : Lazy S} {th : Jmp} {region : List Nat}
    {g : σ} (hd : (HasGen.gen g).drop = false) (hf : Below (HasGen.gen g)) (hx : BGX (HasGen.gen g)) (hn : NOK π (HasGen.gen g) ⟨laz, th⟩)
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
  refine branchesT hlf (π := π1) hq hr (w4.trans (UpW.of_up u5 π1)) (u5.drop.trans d4) (W5.1.below hf) (W5.1.bgx hx) (LOK.up L0 u5) (LOK.up L1 u5) (hop5 j0)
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
    (W8.1.below hf) (W8.1.bgx hx)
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
      Below (HasGen.gen g) → BGX (HasGen.gen g) → NOK π (HasGen.gen g) ⟨laz, th⟩ → HasGen.ok Δ g →
      Ret (sixNextLT lf ws uns kf shut fin cod rp rq rr p q r 3 laz th region) g (Post Δ π T g) := by
  have base : ∀ (k : Nat) (π : Nat → Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (g : σ),
      (HasGen.gen g).drop = false → Below (HasGen.gen g) → BGX (HasGen.gen g) → NOK π (HasGen.gen g) ⟨laz, th⟩ → HasGen.ok Δ g →
      leap laz q r = some Option.none →
      Ret (sixNextLT lf ws uns kf shut fin cod rp rq rr p q r (k + 2) laz th region) g (Post Δ π T g) := by
    intro k π laz th region g hd hf hx hn hok hleap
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
          (u1.below hf) (u1.bgx hx) ⟨rfl, b1, lok_ofSure ⟨fun y hy => absurd hy (HoonSet.mem_empty y), nb_this lt1⟩,
            ntat_ofSure _ _⟩
          (by simp [noneEquivalentL, ofSure, Sure.bunt, noneForks, noneBonds, hs']) q1).mono
          fun nex g' h => Post.trans0 (UpW.of_up u1 π) h
      · exact sixForkT hlf hshut hp hq hr hhp hd hf hx hn c1' hok
    · rename_i c1
      exact sixSimpleT hlf hfin hp hq hr hhp hd hf hx hn (by simpa using c1) hok
  intro π laz th region g hd hf hx hn hok
  obtain ⟨res, el, hres⟩ := hL (HasGen.gen g).re (Lab (HasGen.gen g)) π laz hn.laz
  cases res with
  | none => exact base 1 π laz th region g hd hf hx hn hok el
  | some x =>
    obtain ⟨rest, bys⟩ := x
    obtain ⟨wr, wb, e2⟩ := hres rest bys rfl
    unfold sixNextLT
    simp only [el]
    refine Ret.bind (base 0 π rest th region g hd hf hx ⟨hn.args, hn.th, wr, leap_ntat hL hn.laz el hn.nt⟩ hok e2) fun nex g1 h1 => ?_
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
  intro sup p q r hpre hp hq hr Δ π laz th region g hd hf hx hn
  have hpre' := hpre
  rw [RunPre] at hpre'
  rw [sixNextLC_eqT]
  exact sixT_of liftRet_id wsRet_M kerfRet_M shutRet_M finRet_M hp hq hr (hinted_some p sup hpre'.1)
    (leapOK_runPre sup p q r hpre) π laz th region g hd hf hx hn trivial

/-! ## `+to-straight` after the top run -/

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
