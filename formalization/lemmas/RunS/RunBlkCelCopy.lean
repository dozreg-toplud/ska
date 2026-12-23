import lemmas.RunS.RunNeed
import lemmas.RunS.RunBlkCelOps

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The ops of `+copy-lazy` hold no split (clause (CEL) of `BlkShape` at a merge), track W, 2026-12-23

`copyNeed` (`+copy-need-make-ops`) writes `%mov`s and the ops of `+lax-whole` and `+lax-parts`: no `%hed`, no
`%tal`.  So the ops a merge puts in front of a block are guarded for nothing (`OpsCel.of_noSplit`).  The
induction is the one of `copyNeed_rel` (`RunNeed.lean`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- No op of the list is a `%hed` or a `%tal`. -/
def NoSplit (K : List Pole) : Prop := ∀ p ∈ K, splitOf p = none

theorem NoSplit.cons {p : Pole} {K : List Pole} (hp : splitOf p = none) (h : NoSplit K) : NoSplit (p :: K) :=
  fun q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hp
    · exact h q hq

theorem NoSplit.app {K K' : List Pole} (h : NoSplit K) (h' : NoSplit K') : NoSplit (K ++ K') :=
  fun q hq => (List.mem_append.1 hq).elim (h q) (h' q)

theorem copyNeed_noSplit : ∀ (l r : Need) (ops : List Pole) (g g' : Gen TM) (n : Need) (ops' : List Pole),
    copyNeed l r ops g = some ((n, ops'), g') → NoSplit ops → NoSplit ops'
  | Need.none, r, ops, g, g', n, ops', h, hs => by
    have h' : some ((r, ops), g) = some ((n, ops'), g') := by
      rw [← h]; cases r <;> simp [copyNeed, pure, StateT.pure]
    cases h'; exact hs
  | Need.this rl, Need.none, ops, g, g', n, ops', h, hs => by
    rw [copyNeed_none] at h; cases h; exact hs
  | Need.pair p q, Need.none, ops, g, g', n, ops', h, hs => by
    rw [copyNeed_none] at h; cases h; exact hs
  | Need.both x hd tl, Need.none, ops, g, g', n, ops', h, hs => by
    rw [copyNeed_none] at h; cases h; exact hs
  | Need.lax gl rl hl tl, Need.none, ops, g, g', n, ops', h, hs => by
    rw [copyNeed_none] at h; cases h; exact hs
  | Need.lax gl rl hl tl, Need.lax gr rr hr tr, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.lax gl rl a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_noSplit tl tr _ g1 g' b _ h2 (copyNeed_noSplit hl hr _ g g1 a ops1 h1 (NoSplit.cons rfl (NoSplit.cons rfl hs)))
  | Need.this x, Need.lax gr rr hr tr, ops, g, g', n, ops', h, hs => by
    have e : copyNeed (Map := TM) (Need.this x) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.this x) ops := by simp only [copyNeed]
    rw [e] at h
    exact copyNeed_noSplit (Need.lax gr rr hr tr) (Need.this x) ops g g' n ops' h hs
  | Need.both x hd tl, Need.lax gr rr hr tr, ops, g, g', n, ops', h, hs => by
    have e : copyNeed (Map := TM) (Need.both x hd tl) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.both x hd tl) ops := by simp only [copyNeed]
    rw [e] at h
    exact copyNeed_noSplit (Need.lax gr rr hr tr) (Need.both x hd tl) ops g g' n ops' h hs
  | Need.pair p q, Need.lax gr rr hr tr, ops, g, g', n, ops', h, hs => by
    have e : copyNeed (Map := TM) (Need.pair p q) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.pair p q) ops := by simp only [copyNeed]
    rw [e] at h
    exact copyNeed_noSplit (Need.lax gr rr hr tr) (Need.pair p q) ops g g' n ops' h hs
  | Need.lax gl rl hl tl, Need.this x, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.this x, laxWholeOps x gl rl hl tl ++ ops), g) = some ((n, ops'), g') := h
    cases h'; exact NoSplit.app (laxWholeOps_noSplit _ _ _ _ _) hs
  | Need.lax gl rl hl tl, Need.both x hd td, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd td, laxWholeOps x gl rl hl tl ++ ops), g) = some ((n, ops'), g') := h
    cases h'; exact NoSplit.app (laxWholeOps_noSplit _ _ _ _ _) hs
  | Need.lax gl rl hl tl, Need.pair p q, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.pair a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_noSplit tl q _ g1 g' b _ h2 (copyNeed_noSplit hl p _ g g1 a ops1 h1 (NoSplit.app (by intro p hp; simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl) hs))
  | Need.this rl, Need.this rr, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.this rl, Pole.mov rl rr :: ops), g) = some ((n, ops'), g') := h
    cases h'; exact NoSplit.cons rfl hs
  | Need.this rl, Need.both x hd tl, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd tl, Pole.mov x rl :: ops), g) = some ((n, ops'), g') := h
    cases h'; exact NoSplit.cons rfl hs
  | Need.this rl, Need.pair p q, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.both g.re p q, Pole.mov g.re rl :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'; exact NoSplit.cons rfl hs
  | Need.both x hd tl, Need.this rr, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd tl, Pole.mov x rr :: ops), g) = some ((n, ops'), g') := h
    cases h'; exact NoSplit.cons rfl hs
  | Need.pair p q, Need.this rr, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.both g.re p q, Pole.mov g.re rr :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'; exact NoSplit.cons rfl hs
  | Need.both rl hl tl, Need.both x hr tr, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_noSplit tl tr _ g1 g' b _ h2 (copyNeed_noSplit hl hr _ g g1 a ops1 h1 (NoSplit.cons rfl hs))
  | Need.both rl hl tl, Need.pair p q, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    obtain ⟨x, g0, h0, h⟩ := bindC_some h
    have e0 : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (x, g0) := h0
    cases e0
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl q y.2 >>= fun z => pure (Need.both g.re y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both g.re a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_noSplit tl q _ g1 g' b _ h2 (copyNeed_noSplit hl p _ _ g1 a ops1 h1 (NoSplit.cons rfl hs))
  | Need.pair pl ql, Need.pair pr qr, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql qr y.2 >>= fun z => pure (consNeed y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((consNeed a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_noSplit ql qr _ g1 g' b _ h2 (copyNeed_noSplit pl pr _ g g1 a ops1 h1 hs)
  | Need.pair pl ql, Need.both x hr tr, ops, g, g', n, ops', h, hs => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_noSplit ql tr _ g1 g' b _ h2 (copyNeed_noSplit pl hr _ g g1 a ops1 h1 hs)
termination_by l r => (l.size + r.size, if r.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  all_goals simp [Need.size, Need.isLax]
  all_goals omega

/-- The ops of every merge of a `Mer` hold no split. -/
theorem mer_noSplit {g g' : Gen TM} {T : List Tri} (h : Mer g g' T) : ∀ t ∈ T, NoSplit t.K := by
  induction h with
  | nil g => exact fun t ht => (by cases ht)
  | @cons g ga gb g' t T pair laxl laxr need ops rest ih =>
    intro t' ht'
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact copyNeed_noSplit _ _ _ _ _ _ _ need (fun p hp => by cases hp)
    · exact ih t' ht'

/-- **The ops of the merges at one block are guarded.** -/
theorem triK_opsCel {g g' : Gen TM} {T : List Tri} (h : Mer g g' T) (x : Nat) : OpsCel (triK T x) :=
  OpsCel.of_noSplit (fun p hp => by
    obtain ⟨t, ht, _, hpt⟩ := mem_triK.1 hp
    exact mer_noSplit h t ht p hpt)

#print axioms copyNeed_noSplit
#print axioms triK_opsCel

end Formalization.SkaModel.RunSpec
