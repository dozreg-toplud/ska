import lemmas.RunS.RunVwGate2
import lemmas.RunS.RunCopyLaw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view law of `+copy` (track VC, run one, 2026-12-23)

`+copy` (Hoon `+copy` 6399, `+copy-lazy` 6407, `+copy-need-make-ops` 6660; model `copyL`, `copyLazyL`,
`copyNeed`) makes the block `o = [~ ~ %hop then.first]`, puts the moves of the merge of the two sure needs in
front of `o`, and at every block that holds an entry of both needs puts the moves of the merge of the two
entries in front of that block.  `VwG.copy` is the three view clauses of that step between the side of the two
needs and the side of the merged need:

1. `copyNeed_mvIn`, `mer_mvIn`: **(READ)**.  Every op of `+copy-need-make-ops` is a `%mov` out of a register of
   the MERGED need, or an `%imm` (the ops of `+lax-whole` 6219: `[%mov src r.ned]` with `src` the register of the
   merged `%this` / `%both`, then immediates; `+lax-parts` 6228: immediates).  None reads a destination.
2. `copy_frontE`: the merges of one `+copy`, from the state behind the hop block, are a step `FrontE`
   (`RunVwGate2.lean`): (READ) from 1, (COVER) from `cov` of `mer_law`, (DEFS-AT) from `rK`, (ENT-AT) and `sure`
   from `rN`, `softE` from `CopyMer.labs` at the soft labels with `CopyPre.apart`.
3. `VwG.emitHop`: the hop block (`vw_emit`).
4. `VwG.copy`: 3 then 2 (`VwG.ofFront2`, `VwG.then`).  Its binders are `StOK s`, `CopyPre s first second` and
   the run of `copyL`: what both users (the pair tails, `six_tail`) have at the call.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. (READ): the ops of `+copy-need-make-ops` -/

/-- An op of `+copy-need-make-ops`: a move out of a register of `R`, or an immediate. -/
def MvIn (R : Nat → Prop) (p : Pole) : Prop := (∃ a d, p = Pole.mov a d ∧ R a) ∨ ∃ v d, p = Pole.imm v d

/-- Every op of the list is a move out of `R` or an immediate. -/
def MvOps (R : Nat → Prop) (K : List Pole) : Prop := ∀ p ∈ K, MvIn R p

theorem MvOps.cons {R : Nat → Prop} {p : Pole} {K : List Pole} (hp : MvIn R p) (h : MvOps R K) :
    MvOps R (p :: K) := fun q hq => by
  rcases List.mem_cons.1 hq with rfl | hq
  · exact hp
  · exact h q hq

theorem MvOps.app {R : Nat → Prop} {K K' : List Pole} (h : MvOps R K) (h' : MvOps R K') : MvOps R (K ++ K') :=
  fun q hq => (List.mem_append.1 hq).elim (h q) (h' q)

theorem laxWholeOps_mv {R : Nat → Prop} {x : Nat} (hx : R x) (g r : Nat) (h t : Need) :
    MvOps R (laxWholeOps x g r h t) := by
  intro p hp
  unfold laxWholeOps at hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inl ⟨x, r, rfl, hx⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inr ⟨A 0, g, rfl⟩
    · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hp
      exact Or.inr ⟨A 0, y, rfl⟩

theorem laxPartsOps_mv (R : Nat → Prop) (g r : Nat) : MvOps R (laxPartsOps g r) := by
  intro p hp
  unfold laxPartsOps at hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inr ⟨A 1, g, rfl⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inr ⟨A 0, r, rfl⟩
    · cases hp

theorem flat_consNeed_sub (a b : Need) {x : Nat} (h : x ∈ flattenNeed a ∨ x ∈ flattenNeed b) :
    x ∈ flattenNeed (consNeed a b) := by
  unfold consNeed
  split
  · rename_i hab
    rw [hab.1, hab.2] at h
    simp [flattenNeed] at h
  · simp only [flattenNeed, List.mem_append]
    exact h

/-- **(READ) of `+copy-need-make-ops`**: when every register of the merged need is of `R`, every op that the
loop adds is a move out of `R` or an immediate.  (The induction of `copyNeed_noSplit`.) -/
theorem copyNeed_mvIn {R : Nat → Prop} : ∀ (l r : Need) (ops : List Pole) (g g' : Gen TM) (n : Need)
    (ops' : List Pole), copyNeed l r ops g = some ((n, ops'), g') → (∀ x ∈ flattenNeed n, R x) →
    MvOps R ops → MvOps R ops'
  | Need.none, r, ops, g, g', n, ops', h, hn, hs => by
    have h' : some ((r, ops), g) = some ((n, ops'), g') := by
      rw [← h]; cases r <;> simp [copyNeed, pure, StateT.pure]
    cases h'; exact hs
  | Need.this rl, Need.none, ops, g, g', n, ops', h, hn, hs => by
    rw [copyNeed_none] at h; cases h; exact hs
  | Need.pair p q, Need.none, ops, g, g', n, ops', h, hn, hs => by
    rw [copyNeed_none] at h; cases h; exact hs
  | Need.both x hd tl, Need.none, ops, g, g', n, ops', h, hn, hs => by
    rw [copyNeed_none] at h; cases h; exact hs
  | Need.lax gl rl hl tl, Need.none, ops, g, g', n, ops', h, hn, hs => by
    rw [copyNeed_none] at h; cases h; exact hs
  | Need.lax gl rl hl tl, Need.lax gr rr hr tr, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.lax gl rl a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_mvIn tl tr _ g1 g' b _ h2 (fun x hx => hn x (by simp [flattenNeed, hx]))
      (copyNeed_mvIn hl hr _ g g1 a ops1 h1 (fun x hx => hn x (by simp [flattenNeed, hx]))
        (MvOps.cons (Or.inl ⟨gl, gr, rfl, hn gl (by simp [flattenNeed])⟩)
          (MvOps.cons (Or.inl ⟨rl, rr, rfl, hn rl (by simp [flattenNeed])⟩) hs)))
  | Need.this x, Need.lax gr rr hr tr, ops, g, g', n, ops', h, hn, hs => by
    have e : copyNeed (Map := TM) (Need.this x) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.this x) ops := by simp only [copyNeed]
    rw [e] at h
    exact copyNeed_mvIn (Need.lax gr rr hr tr) (Need.this x) ops g g' n ops' h hn hs
  | Need.both x hd tl, Need.lax gr rr hr tr, ops, g, g', n, ops', h, hn, hs => by
    have e : copyNeed (Map := TM) (Need.both x hd tl) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.both x hd tl) ops := by simp only [copyNeed]
    rw [e] at h
    exact copyNeed_mvIn (Need.lax gr rr hr tr) (Need.both x hd tl) ops g g' n ops' h hn hs
  | Need.pair p q, Need.lax gr rr hr tr, ops, g, g', n, ops', h, hn, hs => by
    have e : copyNeed (Map := TM) (Need.pair p q) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.pair p q) ops := by simp only [copyNeed]
    rw [e] at h
    exact copyNeed_mvIn (Need.lax gr rr hr tr) (Need.pair p q) ops g g' n ops' h hn hs
  | Need.lax gl rl hl tl, Need.this x, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.this x, laxWholeOps x gl rl hl tl ++ ops), g) = some ((n, ops'), g') := h
    cases h'
    exact MvOps.app (laxWholeOps_mv (hn x (by simp [flattenNeed])) _ _ _ _) hs
  | Need.lax gl rl hl tl, Need.both x hd td, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd td, laxWholeOps x gl rl hl tl ++ ops), g) = some ((n, ops'), g') := h
    cases h'
    exact MvOps.app (laxWholeOps_mv (hn x (by simp [flattenNeed])) _ _ _ _) hs
  | Need.lax gl rl hl tl, Need.pair p q, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.pair a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_mvIn tl q _ g1 g' b _ h2 (fun x hx => hn x (by simp [flattenNeed, hx]))
      (copyNeed_mvIn hl p _ g g1 a ops1 h1 (fun x hx => hn x (by simp [flattenNeed, hx]))
        (MvOps.app (laxPartsOps_mv R gl rl) hs))
  | Need.this rl, Need.this rr, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.this rl, Pole.mov rl rr :: ops), g) = some ((n, ops'), g') := h
    cases h'
    exact MvOps.cons (Or.inl ⟨rl, rr, rfl, hn rl (by simp [flattenNeed])⟩) hs
  | Need.this rl, Need.both x hd tl, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd tl, Pole.mov x rl :: ops), g) = some ((n, ops'), g') := h
    cases h'
    exact MvOps.cons (Or.inl ⟨x, rl, rfl, hn x (by simp [flattenNeed])⟩) hs
  | Need.this rl, Need.pair p q, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.both g.re p q, Pole.mov g.re rl :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'
    exact MvOps.cons (Or.inl ⟨g.re, rl, rfl, hn g.re (by simp [flattenNeed])⟩) hs
  | Need.both x hd tl, Need.this rr, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd tl, Pole.mov x rr :: ops), g) = some ((n, ops'), g') := h
    cases h'
    exact MvOps.cons (Or.inl ⟨x, rr, rfl, hn x (by simp [flattenNeed])⟩) hs
  | Need.pair p q, Need.this rr, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    have h' : some ((Need.both g.re p q, Pole.mov g.re rr :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'
    exact MvOps.cons (Or.inl ⟨g.re, rr, rfl, hn g.re (by simp [flattenNeed])⟩) hs
  | Need.both rl hl tl, Need.both x hr tr, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_mvIn tl tr _ g1 g' b _ h2 (fun y hy => hn y (by simp [flattenNeed, hy]))
      (copyNeed_mvIn hl hr _ g g1 a ops1 h1 (fun y hy => hn y (by simp [flattenNeed, hy]))
        (MvOps.cons (Or.inl ⟨x, rl, rfl, hn x (by simp [flattenNeed])⟩) hs))
  | Need.both rl hl tl, Need.pair p q, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    obtain ⟨x, g0, h0, h⟩ := bindC_some h
    have e0 : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (x, g0) := h0
    cases e0
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl q y.2 >>= fun z => pure (Need.both g.re y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both g.re a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_mvIn tl q _ g1 g' b _ h2 (fun y hy => hn y (by simp [flattenNeed, hy]))
      (copyNeed_mvIn hl p _ _ g1 a ops1 h1 (fun y hy => hn y (by simp [flattenNeed, hy]))
        (MvOps.cons (Or.inl ⟨g.re, rl, rfl, hn g.re (by simp [flattenNeed])⟩) hs))
  | Need.pair pl ql, Need.pair pr qr, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql qr y.2 >>= fun z => pure (consNeed y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((consNeed a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_mvIn ql qr _ g1 g' b _ h2 (fun y hy => hn y (flat_consNeed_sub a b (Or.inr hy)))
      (copyNeed_mvIn pl pr _ g g1 a ops1 h1 (fun y hy => hn y (flat_consNeed_sub a b (Or.inl hy))) hs)
  | Need.pair pl ql, Need.both x hr tr, ops, g, g', n, ops', h, hn, hs => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact copyNeed_mvIn ql tr _ g1 g' b _ h2 (fun y hy => hn y (by simp [flattenNeed, hy]))
      (copyNeed_mvIn pl hr _ g g1 a ops1 h1 (fun y hy => hn y (by simp [flattenNeed, hy])) hs)
termination_by l r => (l.size + r.size, if r.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  all_goals simp [Need.size, Need.isLax]
  all_goals omega

/-- **(READ) of the merges**: every op of a merge is a move out of a register of its merged need, or an
immediate. -/
theorem mer_mvIn {g g' : Gen TM} {T : List Tri} (h : Mer g g' T) :
    ∀ t ∈ T, MvOps (fun x => x ∈ flattenNeed t.n) t.K := by
  induction h with
  | nil g => exact fun t ht => (by cases ht)
  | @cons g ga gb g' t T pair laxl laxr need ops rest ih =>
    intro t' ht'
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact copyNeed_mvIn _ _ _ _ _ _ _ need (fun x hx => hx) (fun p hp => by cases hp)
    · exact ih t' ht'

theorem erase_pair_mem {x y ρ : Nat} (h : ρ ∈ [x, y].erase y) : ρ = x := by
  by_cases e : x = y
  · subst e
    simpa using h
  · have h2 : [x, y].erase y = [x] := by simp [e]
    rw [h2] at h
    simpa using h

/-- What a renamed op of `+copy-need-make-ops` reads, when the renaming keeps the registers of `R`. -/
theorem MvIn.reads {R : Nat → Prop} {u : Nat → Nat} {p : Pole} (h : MvIn R p) (hu : ∀ a, R a → u a = a)
    {ρ : Nat} (hρ : ρ ∈ aliasReads (renPole u p)) : R ρ := by
  rcases h with ⟨a, d, rfl, ha⟩ | ⟨v, d, rfl⟩
  · have h1 : ρ ∈ [u a, u d].erase (u d) := hρ
    rw [erase_pair_mem h1, hu a ha]
    exact ha
  · rw [reads_immV] at hρ
    cases hρ

/-! ## 2. The merges of one `+copy` as a step `FrontE` -/

set_option maxHeartbeats 1600000 in
/-- **The merges of `+copy`, behind the hop block, are a step that puts fronts at blocks with entries behind**:
the side before is the two needs at the new block `bo-gen`, the side handed back the merged need there. -/
theorem copy_frontE {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (hok : StOK s) (C : CopyPre s first second) (h : liftS (copyL first second) s = some (nex, s')) :
    nex.th = jmp0 s.g.bo ∧ StOK (hopS s first.th) ∧
    FrontE (first.laz.ents ++ second.ents) nex.laz.ents s.g.bo
      (flattenNeed first.laz.sure.ned ++ flattenNeed second.sure.ned) (flattenNeed nex.laz.sure.ned)
      (hopS s first.th) s' := by
  obtain ⟨gb, hc, rfl⟩ := liftS_some h
  clear h
  obtain ⟨T, U, X⟩ := copy_mer hc hok C
  obtain ⟨hok1, hndTU, hmem⟩ := X.pre hok C
  obtain ⟨ndT, ndU, ndTU⟩ := List.nodup_append.1 hndTU
  have hin : ∀ x ∈ T.flatMap Tri.regs, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second := fun x hx =>
    (hmem x).1 (List.mem_append_left _ hx)
  have hlt : ∀ x, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second → x < s.g.re := fun x hx =>
    hx.elim (C.goal.regs x) (C.regs x)
  have hnc : ∀ x, x ∈ lazyRegs first.laz ∨ x ∈ lazyRegs second → HoonMap.get s.g.cond x = none := fun x hx =>
    hx.elim (C.goal.ncond x) (C.ncond x)
  -- the block of a merge is no soft label and no block of a bond (as in `copy_law`)
  have hTo : ∀ t ∈ T, HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none := by
    intro t ht
    rcases X.blk t ht with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨hok.sofp_none (Nat.le_refl _), hok.soft_none (Nat.le_refl _)⟩
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 h1
      obtain ⟨m, hm, hmm⟩ := List.mem_map.1 h2
      have heo : e.o = t.o := congrArg Req.o hee
      have hmo : m.o = t.o := congrArg Req.o hmm
      have hno : HoonMap.get s.sofp t.o = none := by
        rw [← heo]; exact C.apart e he m hm (heo.trans hmo.symm)
      refine ⟨hno, ?_⟩
      rcases C.goal.ent _ h1 with ⟨_, hs⟩ | hs
      · exact hs
      · have hs' : (HoonMap.get s.sofp t.o).isSome = true := hs
        rw [hno] at hs'; cases hs'
  -- `mer_law` speaks of runs (a library); the facts taken from it here do not (the `haveI` of `mer_dsts`)
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨hok', P, _, _, rN, rK, cov, _⟩ := mer_law (libS := Formalization.SkaModel.Comp.libRow) (gul := A 0) T
    (s := hopS s first.th) X.mer hok1 ndT
    (fun x hx => hlt x (hin x hx)) (fun x hx => hnc x (hin x hx)) hTo
    (fun t ht o' c hc => by
      rcases X.blk t ht with h | ⟨h1, _⟩
      · have h3 := hok.plain_lt (o := o') (c := c) hc
        have h4 := hok.last_lt (o := o') (c := c) hc
        rw [h]; omega
      · exact ⟨(C.goal.own.ent _ h1 o' c hc).2.1.symm, (C.goal.own.ent _ h1 o' c hc).1.symm⟩)
  have hMv := mer_mvIn X.mer
  -- the entries are at old blocks
  have e1 : ∀ e ∈ first.laz.ents, e.o < s.g.bo := fun e he =>
    EntAt.lt hok (C.goal.ent (entReq e) (List.mem_map.2 ⟨e, he, rfl⟩))
  have e2 : ∀ e ∈ second.ents, e.o < s.g.bo := fun e he =>
    EntAt.lt hok (C.ent (entReq e) (List.mem_map.2 ⟨e, he, rfl⟩))
  have eN : ∀ e ∈ nex.laz.ents, e.o < s.g.bo := by
    intro e he
    obtain ⟨q, hq, hqo⟩ := X.ent (entReq e) (List.mem_map.2 ⟨e, he, rfl⟩)
    have hqo' : q.o = e.o := hqo
    rw [← hqo']
    rcases hq with hq | hq
    · exact EntAt.lt hok (C.goal.ent q hq)
    · exact EntAt.lt hok (C.ent q hq)
  -- the requests of a need at the new block: its sure need there, or an entry
  have inA : ∀ (l : Lazy LS) (q : Req), q ∈ about (A 0) s.g.bo l whole →
      q = ⟨s.g.bo, l.sure, A 0, whole⟩ ∨ ∃ e ∈ l.ents, q = entReq e := by
    intro l q hq
    rw [about_eq, entries_entReq] at hq
    rcases List.mem_cons.1 hq with h | h
    · exact Or.inl h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact Or.inr ⟨e, he, rfl⟩
  -- a register of a request of the two needs: of the sure needs at the new block, or of an entry at its block
  have side : ∀ q : Req, q ∈ about (A 0) s.g.bo first.laz whole ++ about (A 0) s.g.bo second whole →
      ∀ ρ ∈ flattenNeed q.sur.ned,
        (q.o = s.g.bo ∧ ρ ∈ flattenNeed first.laz.sure.ned ++ flattenNeed second.sure.ned) ∨
          (q.o < s.g.bo ∧ EntsAt (first.laz.ents ++ second.ents) q.o ρ) := by
    intro q hq ρ hρ
    rcases List.mem_append.1 hq with h | h
    · rcases inA first.laz q h with rfl | ⟨e, he, rfl⟩
      · exact Or.inl ⟨rfl, List.mem_append_left _ hρ⟩
      · exact Or.inr ⟨e1 e he, e, List.mem_append_left _ he, rfl, hρ⟩
    · rcases inA second q h with rfl | ⟨e, he, rfl⟩
      · exact Or.inl ⟨rfl, List.mem_append_right _ hρ⟩
      · exact Or.inr ⟨e2 e he, e, List.mem_append_right _ he, rfl, hρ⟩
  have newSide : ∀ q : Req, q ∈ about (A 0) s.g.bo nex.laz whole →
      (q.o = s.g.bo ∧ q.sur = nex.laz.sure) ∨ (q.o < s.g.bo ∧ ∃ e' ∈ nex.laz.ents, q = entReq e') := by
    intro q hq
    rcases inA nex.laz q hq with rfl | ⟨e, he, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨eN e he, e, he, rfl⟩
  -- the two needs of a merge, and its merged need
  have tOld : ∀ t ∈ T, ∀ ρ ∈ t.regs,
      (t.o = s.g.bo ∧ ρ ∈ flattenNeed first.laz.sure.ned ++ flattenNeed second.sure.ned) ∨
        (t.o < s.g.bo ∧ EntsAt (first.laz.ents ++ second.ents) t.o ρ) := by
    intro t ht ρ hρ
    have hρ' : ρ ∈ flattenNeed t.l.ned ++ flattenNeed t.r.ned := hρ
    rcases List.mem_append.1 hρ' with h | h
    · exact side (t.oldL (A 0) whole)
        (X.olds.mem_iff.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩))) ρ h
    · exact side (t.oldR (A 0) whole)
        (X.olds.mem_iff.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, by simp⟩))) ρ h
  have tNew : ∀ t ∈ T, (t.o = s.g.bo ∧ t.n = nex.laz.sure.ned) ∨
      (t.o < s.g.bo ∧ ∃ e' ∈ nex.laz.ents, e'.o = t.o ∧ e'.sure.ned = t.n) := by
    intro t ht
    rcases newSide (t.new (A 0) whole)
      (X.news.mem_iff.2 (List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩))) with ⟨ho, hs⟩ | ⟨ho, e', he', hq⟩
    · exact Or.inl ⟨ho, congrArg (fun x : Sure LS => x.ned) hs⟩
    · exact Or.inr ⟨ho, e', he', (congrArg Req.o hq).symm, (congrArg (fun q : Req => q.sur.ned) hq).symm⟩
  -- a register of a merge is no proxy
  have unp : ∀ a, HoonMap.get s.g.cond a = none → unproxy s.g.cond a = a := fun a ha => by
    unfold unproxy; rw [ha]
  have nonProxy : ∀ t ∈ T, ∀ a, s.g.re ≤ a ∨ a ∈ t.regs → unproxy s.g.cond a = a := by
    intro t ht a ha
    apply unp
    rcases ha with ha | ha
    · cases hg : HoonMap.get s.g.cond a with
      | none => rfl
      | some e => have := (hok.cond a e hg).1; omega
    · exact hnc a (hin a (List.mem_flatMap.2 ⟨t, ht, ha⟩))
  -- a request of the two needs is taken by a merge, or stays
  have covReq : ∀ q : Req, q ∈ about (A 0) s.g.bo first.laz whole ++ about (A 0) s.g.bo second whole →
      ∀ ρ ∈ flattenNeed q.sur.ned,
        (∃ t ∈ T, t.o = q.o ∧ (ρ ∈ flattenNeed t.n ∨ ρ ∈ t.K.filterMap aliasDst)) ∨ q ∈ U := by
    intro q hq ρ hρ
    rcases List.mem_append.1 (X.olds.mem_iff.1 hq) with h | h
    · left
      obtain ⟨t, ht, hq2⟩ := List.mem_flatMap.1 h
      have hq3 : q = t.oldL (A 0) whole ∨ q = t.oldR (A 0) whole := by simpa using hq2
      rcases hq3 with rfl | rfl
      · exact ⟨t, ht, rfl, cov t ht ρ (List.mem_append_left _ hρ)⟩
      · exact ⟨t, ht, rfl, cov t ht ρ (List.mem_append_right _ hρ)⟩
    · exact Or.inr h
  have dstIn : ∀ {x ρ : Nat} (t : Tri), t ∈ T → t.o = x → ρ ∈ t.K.filterMap aliasDst →
      ρ ∈ (triK T x).filterMap aliasDst := by
    intro x ρ t ht hto hd
    obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
    exact List.mem_filterMap.2 ⟨p, mem_triK.2 ⟨t, ht, hto, hp⟩, hpd⟩
  have hlabs := X.labs (fun o => (HoonMap.get s.sofp o).isSome)
    (fun e he m hm hem => by rw [C.apart e he m hm hem]; rfl)
  have hcd : gb.cond = (hopS s first.th).g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
  refine ⟨X.th, hok1, rfl, rfl, hcd, ?_, ?_, ?_, ?_⟩
  · -- no new block
    intro x hx
    show HoonMap.get gb.blocks x = none
    rw [P.blocks x, hx]; rfl
  · intro x b hb
    refine ⟨triK T x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show HoonMap.get gb.blocks x = _
      rw [P.blocks x, hb]; rfl
    · -- (READ)
      intro i op ρ hi hρ
      left
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hi)
      obtain ⟨t, ht, hto, hpt⟩ := mem_triK.1 hp
      have hR : ρ ∈ flattenNeed t.n := (hMv t ht p hpt).reads
        (fun a ha => nonProxy t ht a ((rN t ht a ha).2)) hρ
      rcases tNew t ht with ⟨_, hn⟩ | ⟨_, e', he', heo, hen⟩
      · exact Or.inl (by rw [← hn]; exact hR)
      · exact Or.inr ⟨e', he', heo.trans hto, by rw [hen]; exact hR⟩
    · -- (COVER) at the new block
      intro hxo ρ hρ
      have hq : ∃ q : Req, q ∈ about (A 0) s.g.bo first.laz whole ++ about (A 0) s.g.bo second whole ∧
          q.o = s.g.bo ∧ ρ ∈ flattenNeed q.sur.ned := by
        rcases List.mem_append.1 hρ with h | h
        · exact ⟨⟨s.g.bo, first.laz.sure, A 0, whole⟩,
            List.mem_append_left _ (by rw [about_eq]; exact List.mem_cons_self), rfl, h⟩
        · exact ⟨⟨s.g.bo, second.sure, A 0, whole⟩,
            List.mem_append_right _ (by rw [about_eq]; exact List.mem_cons_self), rfl, h⟩
      obtain ⟨q, hq, hqo, hρq⟩ := hq
      rcases covReq q hq ρ hρq with ⟨t, ht, hto, h | h⟩ | hU
      · rcases tNew t ht with ⟨_, hn⟩ | ⟨hlt', _⟩
        · exact Or.inl (by rw [← hn]; exact h)
        · omega
      · exact Or.inr (dstIn t ht (by rw [hto, hqo, hxo]) h)
      · exfalso
        rcases X.stay q hU with h | h
        · have := EntAt.lt hok (C.goal.ent q h); omega
        · have := EntAt.lt hok (C.ent q h); omega
    · -- (COVER) at the entries
      rintro ρ ⟨e, he, heo, hρ⟩
      have hel : e.o < s.g.bo := (List.mem_append.1 he).elim (e1 e) (e2 e)
      have hq : entReq e ∈ about (A 0) s.g.bo first.laz whole ++ about (A 0) s.g.bo second whole := by
        rcases List.mem_append.1 he with h | h
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, h, rfl⟩))
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, h, rfl⟩))
      rcases covReq (entReq e) hq ρ hρ with ⟨t, ht, hto, h | h⟩ | hU
      · have hto' : t.o = e.o := hto
        rcases tNew t ht with ⟨hb0, _⟩ | ⟨_, e', he', heo', hen⟩
        · omega
        · exact Or.inl ⟨e', he', by rw [heo', hto', heo], by rw [hen]; exact h⟩
      · have hto' : t.o = e.o := hto
        exact Or.inr (dstIn t ht (hto'.trans heo) h)
      · rcases newSide (entReq e) (X.news.mem_iff.2 (List.mem_append_right _ hU)) with ⟨hb0, _⟩ | ⟨_, e', he', hq'⟩
        · have hb0' : e.o = s.g.bo := hb0
          omega
        · have h1 : e.o = e'.o := congrArg Req.o hq'
          have h2 : e.sure = e'.sure := congrArg Req.sur hq'
          exact Or.inl ⟨e', he', by rw [← h1, heo], by rw [← h2]; exact hρ⟩
    · -- (DEFS-AT)
      intro d hd
      obtain ⟨t, ht, hto, hdt⟩ := triK_dst hd
      obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hdt
      have h1 : s.g.re ≤ d ∨ d ∈ t.regs := (rK t ht p hp d (aliasDst_mem hpd)).2
      refine ⟨?_, nonProxy t ht d h1⟩
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · rcases tOld t ht d h1 with ⟨hb0, hg⟩ | ⟨_, hE⟩
        · exact Or.inr (Or.inl ⟨by rw [← hto, hb0], hg⟩)
        · exact Or.inr (Or.inr (by rw [← hto]; exact hE))
    · -- (ENT-AT)
      rintro ρ ⟨e', he', heo, hρ⟩
      have hq : entReq e' ∈ about (A 0) s.g.bo nex.laz whole :=
        List.mem_cons_of_mem _ (List.mem_map.2 ⟨e', he', rfl⟩)
      rcases List.mem_append.1 (X.news.mem_iff.1 hq) with h | hU
      · obtain ⟨t, ht, hq'⟩ := List.mem_map.1 h
        have h1 : t.o = e'.o := congrArg Req.o hq'
        have h2 : t.n = e'.sure.ned := congrArg (fun q : Req => q.sur.ned) hq'
        rcases (rN t ht ρ (by rw [h2]; exact hρ)).2 with h3 | h3
        · exact Or.inl h3
        · rcases tOld t ht ρ h3 with ⟨hb0, _⟩ | ⟨_, hE⟩
          · have := eN e' he'; omega
          · exact Or.inr (Or.inr (by rw [← heo, ← h1]; exact hE))
      · rcases X.stay _ hU with h | h
        · obtain ⟨e, he, hq'⟩ := List.mem_map.1 h
          have h1 : e.o = e'.o := congrArg Req.o hq'
          have h2 : e.sure = e'.sure := congrArg Req.sur hq'
          exact Or.inr (Or.inr ⟨e, List.mem_append_left _ he, h1.trans heo, by rw [h2]; exact hρ⟩)
        · obtain ⟨e, he, hq'⟩ := List.mem_map.1 h
          have h1 : e.o = e'.o := congrArg Req.o hq'
          have h2 : e.sure = e'.sure := congrArg Req.sur hq'
          exact Or.inr (Or.inr ⟨e, List.mem_append_right _ he, h1.trans heo, by rw [h2]; exact hρ⟩)
  · -- the entries at soft labels are kept
    intro e hs
    have hs' : (HoonMap.get s.sofp e.o).isSome = true := hs
    constructor
    · intro he
      have hf : e ∈ nex.laz.ents.filter (fun e => (HoonMap.get s.sofp e.o).isSome) :=
        List.mem_filter.2 ⟨he, hs'⟩
      rw [hlabs] at hf
      rcases List.mem_append.1 hf with h1 | h1
      · exact List.mem_append_left _ (List.mem_filter.1 h1).1
      · exact List.mem_append_right _ (List.mem_filter.1 h1).1
    · intro he
      have hf : e ∈ first.laz.ents.filter (fun e => (HoonMap.get s.sofp e.o).isSome) ++
          second.ents.filter (fun e => (HoonMap.get s.sofp e.o).isSome) := by
        rcases List.mem_append.1 he with h1 | h1
        · exact List.mem_append_left _ (List.mem_filter.2 ⟨h1, hs'⟩)
        · exact List.mem_append_right _ (List.mem_filter.2 ⟨h1, hs'⟩)
      rw [← hlabs] at hf
      exact (List.mem_filter.1 hf).1
  · -- a sure register handed back is new or of the two sure needs
    intro r hr
    have hq : (⟨s.g.bo, nex.laz.sure, A 0, whole⟩ : Req) ∈ about (A 0) s.g.bo nex.laz whole := by
      rw [about_eq]; exact List.mem_cons_self
    rcases List.mem_append.1 (X.news.mem_iff.1 hq) with h | hU
    · obtain ⟨t, ht, hq'⟩ := List.mem_map.1 h
      have h1 : t.o = s.g.bo := congrArg Req.o hq'
      have h2 : t.n = nex.laz.sure.ned := congrArg (fun q : Req => q.sur.ned) hq'
      rcases (rN t ht r (by rw [h2]; exact hr)).2 with h3 | h3
      · exact Or.inl h3
      · rcases tOld t ht r h3 with ⟨_, hg⟩ | ⟨hlt', _⟩
        · exact Or.inr hg
        · omega
    · exfalso
      rcases X.stay _ hU with h | h
      · have := EntAt.lt hok (C.goal.ent _ h)
        exact Nat.lt_irrefl _ this
      · have := EntAt.lt hok (C.ent _ h)
        exact Nat.lt_irrefl _ this

/-! ## 3. The hop block, and the facts of a state that the consumer asks -/

/-- **The block `[~ ~ %hop th]`**: the side is handed back unchanged at the new block. -/
theorem VwG.emitHop {s : GenSf TM} {E : List (LazyEnt LS)} {th : Jmp} {g : List Nat}
    (hok : StOK s) (ha : th.args = []) (ht : th.there < s.g.bo) (hE : ∀ e ∈ E, e.o < s.g.bo) :
    VwG s (hopS s th) E th.there g E s.g.bo g := by
  have hbl' : renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩ =
      ⟨[], [], Termin.hop (renJmp (unproxy s.g.cond) th)⟩ := rfl
  have K := fun (F : List (LazyEnt LS)) (hF : FlightOK s F) =>
    vw_emit (s1 := s) (s0 := s) (b := ⟨[], [], Termin.hop th⟩) (H := [th.there]) (gs := g) (sr := g)
      (F := E ++ F) rfl rfl rfl rfl rfl hok (by omega)
      (fun e he => (List.mem_append.1 he).elim (hE e) (hF e))
      (by intro t ht'; simp [finTargets] at ht'; rw [ht']; exact ht)
      (by intro j hj; simp [getJmps] at hj; rw [hj]; exact ha)
      (by
        rw [hbl']
        intro i r hr _ _
        rcases readAt_iff.1 hr with ⟨op', hop, h⟩ | ⟨-, h⟩
        · simp at hop
        · simp [finRegs, Opt.jmpRegs, renJmp, ha] at h)
      (by intro t ht'; simp [finTargets] at ht'; exact List.mem_singleton.2 ht')
      (fun r hr _ => hr)
  exact ⟨fun F hF _ => (K F hF).1, fun F X' hF _ _ _ hND _ => ⟨(K F hF).2.1 hND, (K F hF).2.2.1 _⟩,
    fun F X' hF _ _ _ hS => ⟨(K F hF).2.2.2.1 hS.1, (K F hF).2.2.2.2 _ _⟩⟩

theorem jmpArg_finRegs {fin : Termin} {j : Jmp} {r : Nat} (hj : j ∈ getJmps fin) (hr : some r ∈ j.args) :
    r ∈ finRegs fin := by
  have hjr : r ∈ Opt.jmpRegs j := List.mem_filterMap.2 ⟨some r, hr, rfl⟩
  cases fin <;> simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
  all_goals first
    | (rcases hj with rfl | rfl <;> simp [finRegs, hjr])
    | (subst hj; simp [finRegs, hjr])

/-- No jump of a block, read through the proxies, passes a register at or above `re-gen`. -/
theorem StOK.vargs {s : GenSf TM} (hok : StOK s) : ∀ k b, HoonMap.get s.g.blocks k = some b →
    ∀ j ∈ getJmps (renFin (unproxy s.g.cond) b.fin), ∀ r, some r ∈ j.args → r < s.g.re := by
  intro k b hb j hj r hr
  rw [getJmps_ren] at hj
  obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj
  have hr' : some r ∈ j0.args.map (Option.map (unproxy s.g.cond)) := hr
  obtain ⟨a, ha, e⟩ := List.mem_map.1 hr'
  cases a with
  | none => cases e
  | some r0 =>
    have e' : unproxy s.g.cond r0 = r := by simpa using e
    rw [← e']
    exact unproxy_lt hok (hok.uses k b hb r0 (List.mem_append_right _ (jmpArg_finRegs hj0 ha)))

/-- A way that does not end where it starts enters its end by a jump. -/
theorem gFrom_into {G : BG} {x z : Nat} (h : GFrom G x z) :
    x ≠ z → ∃ y b j, G y = some b ∧ j ∈ getJmps b.fin ∧ j.there = z := by
  induction h with
  | refl x => exact fun hne => absurd rfl hne
  | @step x z b j hb hj _ ih =>
    intro _
    by_cases e : j.there = z
    · exact ⟨x, b, j, hb, hj, e⟩
    · exact ih e

/-- No old block reaches the hop block: nothing jumps to it. -/
theorem hop_noReach {s : GenSf TM} (hok : StOK s) {th : Jmp} (ht : th.there < s.g.bo) (E : List (LazyEnt LS))
    {c : Nat} (hc : c < s.g.bo) : ¬ GFrom (viewE E (hopS s th)) c s.g.bo := by
  intro hg
  obtain ⟨y, b, j, hb, hj, hjt⟩ := gFrom_into hg (Nat.ne_of_lt hc)
  obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf E _ hb
  have hin := hjj j hj
  rw [hjt] at hin
  have hb0' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo (⟨[], [], Termin.hop th⟩ : Blob)) y = some b0 := hb0
  rw [HoonMap.get_put] at hb0'
  by_cases hy : y = s.g.bo
  · rw [if_pos hy] at hb0'
    cases hb0'
    simp [finTargets] at hin
    omega
  · rw [if_neg hy] at hb0'
    have := (hok.lab y b0 hb0').2 _ hin
    omega

/-- No block jumps to the hop block. -/
theorem hop_noJmpV {s : GenSf TM} (hok : StOK s) {th : Jmp} (ht : th.there < s.g.bo) :
    ∀ y b0, HoonMap.get (hopS s th).g.blocks y = some b0 → s.g.bo ∉ finTargets b0.fin :=
  (((NoJmp.of_ge hok (Nat.le_refl _)).emit ⟨[], [], Termin.hop th⟩ (fun hm => by
    have := List.mem_singleton.1 hm
    omega)) : NoJmp (hopS s th) s.g.bo).blk

/-! ## 4. The view law of `+copy` -/

/-- **The view law of `+copy`**: the three view clauses between the side of the two needs at `then.first` and
the side of the merged need at the new block. -/
theorem VwG.copy {s s' : GenSf TM} {first : NextL LS} {second : Lazy LS} {nex : NextL LS}
    (hok : StOK s) (C : CopyPre s first second)
    (h : liftS (copyL first second) s = some (nex, s')) :
    VwG s s' (first.laz.ents ++ second.ents) first.th.there
      (flattenNeed first.laz.sure.ned ++ flattenNeed second.sure.ned)
      nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned) := by
  obtain ⟨hth, hok1, hF⟩ := copy_frontE hok C h
  obtain ⟨bt, hbt, _⟩ := C.goal.th_blk
  have ht : first.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hE : ∀ e ∈ first.laz.ents ++ second.ents, e.o < s.g.bo := fun e he =>
    (List.mem_append.1 he).elim
      (fun h1 => EntAt.lt hok (C.goal.ent (entReq e) (List.mem_map.2 ⟨e, h1, rfl⟩)))
      (fun h1 => EntAt.lt hok (C.ent (entReq e) (List.mem_map.2 ⟨e, h1, rfl⟩)))
  have A := VwG.emitHop (g := flattenNeed first.laz.sure.ned ++ flattenNeed second.sure.ned) hok
    C.goal.th_args ht hE
  have B := VwG.ofFront2 hF
    (fun k b hb => by
      cases hp : HoonMap.get (hopS s first.th).sofp k with
      | none => rfl
      | some p =>
        have := (hok1.soft.lab k p hp).2
        rw [hb] at this; cases this)
    (StOK.vargs hok1)
    (fun c e y hc hy => unproxy_lt hok1 (hok1.soft.req c e hc y hy).1)
    (fun F _ c e y hc _ _ => hop_noReach hok ht _ (hok.key_lt hc))
    (hop_noJmpV hok ht) (hok.soft_none (Nat.le_refl _)) hok1.sofp
  rw [hth]
  exact A.then B (Nat.le_succ _) (Nat.le_refl _) (fun q hq => Or.inr ⟨q, hq, rfl⟩) (fun l _ h => h)
    (fun r hr => Or.inr hr)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.copyNeed_mvIn
#print axioms Formalization.SkaModel.Total.mer_mvIn
#print axioms Formalization.SkaModel.Total.copy_frontE
#print axioms Formalization.SkaModel.Total.VwG.emitHop
#print axioms Formalization.SkaModel.Total.StOK.vargs
#print axioms Formalization.SkaModel.Total.hop_noReach
#print axioms Formalization.SkaModel.Total.hop_noJmpV
#print axioms Formalization.SkaModel.Total.VwG.copy
