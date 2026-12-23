import lemmas.RunS.RunEpiPath

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (CHAIN): `last` and `plain` of an open call have one way in

(Track RN1, fortieth run, Fable 5.2, 2026-12-22.)

`callS_of` (`RunSoftRest.lean`) still takes four facts of the edges of an open call `c` at the block of the bond
`o`: the block `last` is jumped to from `o` only (`lastPred`), it is where no call goes on (`outL`), and of a
deferred `%mean` the block `plain` is jumped to from `last` only (`plainPred`) and is where no call goes on
(`outP`).  `+soft-bond` emits `last`, the block of the bond and the head in a row, each a hop to the one before,
right behind the block `plain` of the call, so at the birth the four facts hold; they hold on because no later
step jumps to `last` or `plain` of an open call: the targets of a goal are none ((OWN)), and a block that
`+meet-lax` puts in front of what an old block held jumps where that block jumped.

This file states the fact on the EDGES (`Edge` of `RunEpiPath.lean`: a jump of the open code, or the `out` of an
open call that is no tail call), so that `outL` and `outP` are in it, and for EVERY kind (the two facts of
`plain` hold of a call of kind 0 too):

* `ChainAt s o c`, `Chain s`: every edge into `c.last` is from `o`, every edge into `c.plain` is from `c.last`.
* `ChainAt.lastPred`, `.plainPred`, `Chain.outL`, `Chain.outP`: the four clauses of `CallS`.
* `EJh.noHome`: in a frame of the edges with homes, an old block all of whose edges behind the step go to old
  labels is the home of no new block.  (A block with a home is jumped to; going back along the jumps one stays
  among the new blocks of that home or arrives at the home itself, and the rank of `StOK.acyc` grows on the way
  and is bounded over the labels below `bo-gen`.)
* `Chain.step`: (CHAIN) of an old call behind a step that has the frame of the edges `EJ` toward targets that
  are `last` and `plain` of no call.  Neither the block of the bond nor `last` is the home of a new block
  (`EJh.noHome`: (SHAPE) says they are hops to old labels), so no block that `+meet-lax` makes jumps to `last` or
  `plain`.
* `ChainAt.step`: the same of ONE call, whose `last` and `plain` no target is.
* `ChainN n s`: the clause that the posts carry (`Post.chain`, `PostN1.chain`): a call open at a block at or
  above `n` has its `plain` at or above `n`, and (CHAIN).  It asks nothing of the targets of the goal: a target
  below `n` is below `plain`.  `ChainN.ofSame`, `ChainN.seq` (a call behind a call), `Chain.ofN` ((CHAIN) of the
  whole state behind a call).
* `Chain.born`, `ChainN.born` (`RunChainBorn.lean`): behind the birth of a call (`bornS`).

The posts carry the clause since the same run (`Post.chain` in `RunLawA.lean`, `PostN1.chain` in `RunNext.lean`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {ans : CallAns}

/-- **(CHAIN) of one open call**: every edge into `last` is from the block of the bond, every edge into `plain`
is from `last`. -/
def ChainAt (s : GenSf TM) (o : Nat) (c : SoftCall) : Prop :=
  (∀ u, Edge s u c.last → u = o) ∧ (∀ u, Edge s u c.plain → u = c.last)

/-- **(CHAIN)**: of every open call. -/
def Chain (s : GenSf TM) : Prop := ∀ o c, HoonMap.get s.soft o = some c → ChainAt s o c

theorem Chain.ofNone {s : GenSf TM} (h : ∀ o, HoonMap.get s.soft o = none) : Chain s :=
  fun o c hc => by rw [h o] at hc; cases hc

/-- (CHAIN) is a fact of the jumps of the blocks and of the open calls. -/
theorem Chain.same {s s' : GenSf TM} (h : Chain s) (hg : s'.g.blocks = s.g.blocks) (hso : s'.soft = s.soft) :
    Chain s' := by
  intro o c hc'
  rw [hso] at hc'
  exact ⟨fun u h' => (h o c hc').1 u (h'.same hg hso), fun u h' => (h o c hc').2 u (h'.same hg hso)⟩

/-- `lastPred` of `CallS`. -/
theorem ChainAt.lastPred {s : GenSf TM} {o : Nat} {c : SoftCall} (h : ChainAt s o c) :
    ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = c.last → x = o :=
  fun x b hb j hj e => h.1 x (Or.inl ⟨b, j, hb, hj, e⟩)

/-- `plainPred` of `CallS` (at every kind). -/
theorem ChainAt.plainPred {s : GenSf TM} {o : Nat} {c : SoftCall} (h : ChainAt s o c) :
    ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = c.plain → x = c.last :=
  fun x b hb j hj e => h.2 x (Or.inl ⟨b, j, hb, hj, e⟩)

/-- `outL` of `CallS`: no call goes on at `last` of an open call.  A call that did would be the call itself
((CHAIN)), and `last` is above where it goes on: `last` hops to `plain`, which hops there. -/
theorem Chain.outL {s : GenSf TM} (hok : StOK s) (hC : Chain s) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) :
    ∀ o' e', HoonMap.get s.soft o' = some e' → e'.kin ≠ 1 → e'.out ≠ e.last := by
  intro o' e' he' hk heq
  have hu : o' = o := (hC o e he).1 o' (Or.inr ⟨e', he', hk, heq⟩)
  subst hu
  rw [he] at he'
  cases he'
  obtain ⟨rank, hr1, _⟩ := hok.acyc
  have S := hok.dom.shape o' e he
  obtain ⟨bL, hbL, _, hfL⟩ := S.last
  have r1 : rank e.plain < rank e.last := hr1 e.last bL hbL e.plain (by rw [hfL]; simp [finTargets, jmp0])
  have hk02 : e.kin = 0 ∨ e.kin = 2 := by have := S.kin; omega
  have r2 : rank e.out < rank e.plain := by
    rcases hk02 with h0 | h2
    · exact hr1 e.plain _ (S.plain0 h0) e.out (by simp [finTargets, jmp0])
    · obtain ⟨bP, hbP, hfP⟩ := S.plain2 h2
      exact hr1 e.plain bP hbP e.out (by rw [hfP]; simp [finTargets, jmp0])
  rw [heq] at r2
  omega

/-- `outP` of `CallS` (at every kind): no call goes on at `plain` of an open call.  The block of a bond that did
would be `last` ((CHAIN)), and `last` is the block of no bond: the block of the bond jumps to it ((DOM)). -/
theorem Chain.outP {s : GenSf TM} (hok : StOK s) (hC : Chain s) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) :
    ∀ o' e', HoonMap.get s.soft o' = some e' → e'.kin ≠ 1 → e'.out ≠ e.plain := by
  intro o' e' he' hk heq
  have hu : o' = e.last := (hC o e he).2 o' (Or.inr ⟨e', he', hk, heq⟩)
  subst hu
  obtain ⟨bO, hbO, _, hfO⟩ := (hok.dom.shape o e he).bond
  have hp := (hok.dom.pred o bO hbO e.last (by rw [hfO]; simp [finTargets, jmp0]) e' he').2
  rw [he] at hp
  cases hp

/-! ## A block whose edges go to old labels is no home -/

/-- A function is bounded over the numbers below `k`. -/
theorem bound_below (f : Nat → Nat) : ∀ k : Nat, ∃ M, ∀ x, x < k → f x ≤ M
  | 0 => ⟨0, fun x h => absurd h (Nat.not_lt_zero x)⟩
  | k + 1 => by
    obtain ⟨M, hM⟩ := bound_below f k
    refine ⟨max M (f k), fun x hx => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
    · exact Nat.le_trans (hM x h) (Nat.le_max_left _ _)
    · rw [h]; exact Nat.le_max_right _ _

/-- The rank of `StOK.acyc` falls along an edge. -/
theorem Edge.rank {s : GenSf TM} {rank : Nat → Nat}
    (hr1 : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o)
    (hr2 : ∀ o e, HoonMap.get s.soft o = some e → e.kin ≠ 1 → rank e.out < rank o) {u t : Nat}
    (he : Edge s u t) : rank t < rank u := by
  rcases he.blk with ⟨b0, hb, ht⟩ | ⟨c, hc, hk, rfl⟩
  · exact hr1 u b0 hb t ht
  · exact hr2 u c hc hk

/-- **An old block all of whose edges behind the step go to old labels is the home of no new block.** -/
theorem EJh.noHome {n : Nat} {s s' : GenSf TM} {T : Nat → Prop} {h : Nat → Option Nat} (H : EJh n s s' T h)
    (hok' : StOK s') {c0 : Nat} (hc : ∀ t, Edge s' c0 t → t < n) : ∀ u, n ≤ u → h u ≠ some c0 := by
  obtain ⟨rank, hr1, hr2⟩ := hok'.acyc
  obtain ⟨M, hM⟩ := bound_below rank s'.g.bo
  have key : ∀ d u, n ≤ u → h u = some c0 → M - rank u ≤ d → False := by
    intro d
    induction d with
    | zero =>
      intro u hu hf hd
      obtain ⟨_, y, hy⟩ := H.ent u c0 hu hf
      have h1 := Edge.rank hr1 hr2 hy
      have h2 := hM y (Edge.lt hok' hy).1
      omega
    | succ d ih =>
      intro u hu hf hd
      obtain ⟨_, y, hy⟩ := H.ent u c0 hu hf
      have h1 := Edge.rank hr1 hr2 hy
      have h2 := hM y (Edge.lt hok' hy).1
      rcases Nat.lt_or_ge y n with hyn | hyn
      · rcases H.old y u hyn hy with ⟨hlt, _⟩ | ⟨_, hfy⟩
        · omega
        · rw [hf] at hfy
          cases hfy
          have := hc u hy
          omega
      · cases hfy : h y with
        | none =>
          rcases H.spine y u hyn hfy hy with ⟨_, hfu⟩ | ⟨hlt, _⟩
          · rw [hf] at hfu; cases hfu
          · omega
        | some c1 =>
          rcases H.home y u c1 hyn hfy hy with ⟨_, hfu⟩ | ⟨hlt, _⟩
          · rw [hf] at hfu
            cases hfu
            exact ih y hyn hfy (by omega)
          · omega
  exact fun u hu hf => key (M - rank u) u hu hf (Nat.le_refl _)

/-! ## (CHAIN) behind a step -/

/-- The label is `last` and `plain` of no open call (two of the three clauses of (OWN)). -/
def OwnLP (s : GenSf TM) (t : Nat) : Prop :=
  ∀ x c, HoonMap.get s.soft x = some c → t ≠ c.last ∧ t ≠ c.plain

theorem Own.lp {s : GenSf TM} {t : Nat} (h : Own s t) : OwnLP s t := fun x c hc => ⟨(h x c hc).1, (h x c hc).2.1⟩

/-- **(CHAIN) of one old call behind a step** with the frame of the edges toward targets that are neither
`last` nor `plain` of the call.  The call was open at the same block; where it goes on is an old label. -/
theorem ChainAt.step {s s' : GenSf TM} {T : Nat → Prop} {o : Nat} {c c' : SoftCall} (hCc : ChainAt s o c)
    (hE : EJ s.g.bo s s' T) (hok : StOK s) (hok' : StOK s')
    (hT : ∀ t, T t → t < s.g.bo → t ≠ c.last ∧ t ≠ c.plain)
    (hc : HoonMap.get s.soft o = some c) (hc' : HoonMap.get s'.soft o = some c')
    (hout : c'.kin ≠ 1 → c'.out < s.g.bo) : ChainAt s' o c' := by
  obtain ⟨h, H⟩ := hE
  have S := hok.dom.shape o c hc
  have S' := hok'.dom.shape o c' hc'
  have ho : o < s.g.bo := hok.key_lt hc
  have el : c'.last = c.last := by have := S.pos; have := S'.pos; omega
  have ep : c'.plain = c.plain := by have := S.pos; have := S'.pos; omega
  have hl : c.last < s.g.bo := hok.last_lt hc
  have hp : c.plain < s.g.bo := hok.plain_lt hc
  -- the edges of the block of the bond and of `last` behind the step go to old labels
  have eO : ∀ t, Edge s' o t → t < s.g.bo := by
    intro t he
    rcases he.blk with ⟨b0, hb, ht⟩ | ⟨c2, hc2, hk, rfl⟩
    · obtain ⟨b, hb', _, hf⟩ := S'.bond
      rw [hb] at hb'
      cases hb'
      rw [hf] at ht
      have : t = c'.last := by simpa [finTargets, jmp0] using ht
      omega
    · rw [hc'] at hc2
      cases hc2
      exact hout hk
  have eL : ∀ t, Edge s' c.last t → t < s.g.bo := by
    intro t he
    rcases he.blk with ⟨b0, hb, ht⟩ | ⟨c2, hc2, _, _⟩
    · obtain ⟨b, hb', _, hf⟩ := S'.last
      rw [el, hb] at hb'
      cases hb'
      rw [hf] at ht
      have : t = c'.plain := by simpa [finTargets, jmp0] using ht
      omega
    · exfalso
      obtain ⟨bO, hbO, _, hfO⟩ := S'.bond
      have hq := (hok'.dom.pred o bO hbO c'.last (by rw [hfO]; simp [finTargets, jmp0]) c2
        (by rw [el]; exact hc2)).2
      rw [hc'] at hq
      cases hq
  constructor
  · intro u he
    rw [el] at he
    rcases Nat.lt_or_ge u s.g.bo with hu | hu
    · rcases H.old u _ hu he with ⟨_, he0⟩ | ⟨hge, _⟩
      · exact hCc.1 u he0
      · omega
    · cases hf : h u with
      | none =>
        rcases H.spine u _ hu hf he with ⟨hge, _⟩ | ⟨hlt, hTt⟩
        · omega
        · exact absurd rfl (hT _ hTt hlt).1
      | some c0 =>
        rcases H.home u _ c0 hu hf he with ⟨hge, _⟩ | ⟨_, he0⟩
        · omega
        · have e0 : c0 = o := hCc.1 c0 he0
          subst e0
          exact absurd hf (H.noHome hok' eO u hu)
  · intro u he
    rw [ep] at he
    rw [el]
    rcases Nat.lt_or_ge u s.g.bo with hu | hu
    · rcases H.old u _ hu he with ⟨_, he0⟩ | ⟨hge, _⟩
      · exact hCc.2 u he0
      · omega
    · cases hf : h u with
      | none =>
        rcases H.spine u _ hu hf he with ⟨hge, _⟩ | ⟨hlt, hTt⟩
        · omega
        · exact absurd rfl (hT _ hTt hlt).2
      | some c0 =>
        rcases H.home u _ c0 hu hf he with ⟨hge, _⟩ | ⟨_, he0⟩
        · omega
        · have e0 : c0 = c.last := hCc.2 c0 he0
          subst e0
          exact absurd hf (H.noHome hok' eL u hu)

/-- **(CHAIN) of an old call behind a step** with the frame of the edges toward targets that are `last` and
`plain` of no call of the state before. -/
theorem Chain.step {s s' : GenSf TM} {T : Nat → Prop} (hC : Chain s) (hE : EJ s.g.bo s s' T) (hok : StOK s)
    (hok' : StOK s') (hT : ∀ t, T t → t < s.g.bo → OwnLP s t) {o : Nat} {c c' : SoftCall}
    (hc : HoonMap.get s.soft o = some c) (hc' : HoonMap.get s'.soft o = some c')
    (hout : c'.kin ≠ 1 → c'.out < s.g.bo) : ChainAt s' o c' :=
  (hC o c hc).step hE hok hok' (fun t ht hlt => hT t ht hlt o c hc) hc hc' hout

/-- **(CHAIN) behind a step that opens no call**: the frame of the edges, the targets are `last` and `plain` of
no call, and every call of the state behind is a call of the state before at the same block. -/
theorem Chain.stepAll {s s' : GenSf TM} {T : Nat → Prop} (hC : Chain s) (hE : EJ s.g.bo s s' T) (hok : StOK s)
    (hok' : StOK s') (hT : ∀ t, T t → t < s.g.bo → OwnLP s t)
    (hold : ∀ o c', HoonMap.get s'.soft o = some c' →
      ∃ c, HoonMap.get s.soft o = some c ∧ (c'.kin ≠ 1 → c'.out < s.g.bo)) : Chain s' := by
  intro o c' hc'
  obtain ⟨c, hc, hout⟩ := hold o c' hc'
  exact hC.step hE hok hok' hT hc hc' hout

/-- `hold` of `Chain.stepAll` when the open calls are the same. -/
theorem hold_same {s s' : GenSf TM} (hok : StOK s) (hso : s'.soft = s.soft) :
    ∀ o c', HoonMap.get s'.soft o = some c' →
      ∃ c, HoonMap.get s.soft o = some c ∧ (c'.kin ≠ 1 → c'.out < s.g.bo) := by
  intro o c' hc'
  rw [hso] at hc'
  exact ⟨c', hc', fun hk => hok.soft.out o c' hc' hk⟩
/-- A label at or above `bo-gen` of a state with the same calls is `last` and `plain` of none. -/
theorem OwnLP.of_top {s s' : GenSf TM} (hs : SoftTop s) (hok' : StOK s') (hso : s'.soft = s.soft) {t : Nat}
    (ht : s.g.bo ≤ t) : OwnLP s' t := fun x c hc => by
  have S := (hok'.dom.shape x c hc).pos
  have hx : x < s.g.bo := by
    rcases Nat.lt_or_ge x s.g.bo with h | h
    · exact h
    · rw [hso, hs x h] at hc; cases hc
  constructor <;> omega

/-! ## The clause of the posts -/

/-- **(CHAIN) of the calls that a call of `$` opens**: a call open at a block at or above `n` has its `plain` at
or above `n` (`+soft-bond` emits the four blocks of a call in a row), and (CHAIN). -/
def ChainN (n : Nat) (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → n ≤ o → n ≤ c.plain ∧ ChainAt s o c

theorem ChainN.chain {s : GenSf TM} (h : ChainN 0 s) : Chain s := fun o c hc => (h o c hc (Nat.zero_le _)).2

/-- Every call of the state behind is at a block where a call of the state before is open: none is at or above
its `bo-gen`. -/
theorem ChainN.ofOld {s s' : GenSf TM} (hs : SoftTop s)
    (hold : ∀ o c', HoonMap.get s'.soft o = some c' → ∃ c, HoonMap.get s.soft o = some c) :
    ChainN s.g.bo s' := fun o c' hc' hn => by
  obtain ⟨c, hc⟩ := hold o c' hc'
  rw [hs o hn] at hc
  cases hc

/-- No call is opened where none was open (the form of `BornP.keys`). -/
theorem ChainN.ofKeys {s s' : GenSf TM} (hs : SoftTop s)
    (hk : ∀ x, HoonMap.get s.soft x = Option.none → HoonMap.get s'.soft x = Option.none) : ChainN s.g.bo s' :=
  fun o c' hc' hn => by
    rw [hk o (hs o hn)] at hc'
    cases hc'

theorem ChainN.ofSame {s s' : GenSf TM} (hs : SoftTop s) (hso : s'.soft = s.soft) : ChainN s.g.bo s' :=
  ChainN.ofKeys hs (fun x h => by rw [hso]; exact h)

theorem ChainN.refl {s : GenSf TM} (hs : SoftTop s) : ChainN s.g.bo s := ChainN.ofSame hs rfl

/-- The clause reads the blocks and the calls only. -/
theorem ChainN.same {n : Nat} {s s' : GenSf TM} (h : ChainN n s) (hg : s'.g.blocks = s.g.blocks)
    (hso : s'.soft = s.soft) : ChainN n s' := fun o c hc hn => by
  rw [hso] at hc
  obtain ⟨h1, h2⟩ := h o c hc hn
  exact ⟨h1, fun u he => h2.1 u (he.same hg hso), fun u he => h2.2 u (he.same hg hso)⟩

/-- **The frame of the old calls** that the clause reads: a call open at an old block behind the step was open
at that block, and where it goes on is an old label. -/
def SoftFr (s s' : GenSf TM) : Prop :=
  ∀ o c', o < s.g.bo → HoonMap.get s'.soft o = some c' →
    ∃ c, HoonMap.get s.soft o = some c ∧ (c'.kin ≠ 1 → c'.out < s.g.bo)

theorem SoftFr.of_eq {s s' : GenSf TM} (hl : SoftLt s)
    (h : ∀ o, o < s.g.bo → HoonMap.get s'.soft o = HoonMap.get s.soft o) : SoftFr s s' :=
  fun o c' ho hc' => by
    rw [h o ho] at hc'
    exact ⟨c', hc', fun hk => (hl o c' hc' hk).2⟩

theorem SoftFr.of_same {s s' : GenSf TM} (hl : SoftLt s) (hso : s'.soft = s.soft) : SoftFr s s' :=
  SoftFr.of_eq hl (fun o _ => by rw [hso])

/-- From a frame of the records that keeps the kind and `out`. -/
theorem SoftFr.of_rec {s s' : GenSf TM} (hl : SoftLt s)
    (h : ∀ o, o < s.g.bo → ∀ c', HoonMap.get s'.soft o = some c' →
      ∃ c, HoonMap.get s.soft o = some c ∧ c'.kin = c.kin ∧ c'.out = c.out) : SoftFr s s' :=
  fun o c' ho hc' => by
    obtain ⟨c, hc, e1, e2⟩ := h o ho c' hc'
    exact ⟨c, hc, fun hk => by rw [e2]; exact (hl o c hc (by rw [← e1]; exact hk)).2⟩

/-- **A call behind a call.**  The second has the frame of the edges toward targets of which those at or above
`n` are `last` and `plain` of no call (the block that the first hands back, (OWN)); a target below `n` is below
`plain` of every call that the first opened. -/
theorem ChainN.seq {n : Nat} {s1 s' : GenSf TM} {T : Nat → Prop} (h1 : ChainN n s1) (h2 : ChainN s1.g.bo s')
    (hE : EJ s1.g.bo s1 s' T) (hok1 : StOK s1) (hok' : StOK s') (hn : n ≤ s1.g.bo) (hso : SoftFr s1 s')
    (hT : ∀ t, T t → n ≤ t → t < s1.g.bo → OwnLP s1 t) : ChainN n s' := by
  intro o c' hc' ho
  rcases Nat.lt_or_ge o s1.g.bo with hlt | hge
  · obtain ⟨c, hc1, hout⟩ := hso o c' hlt hc'
    obtain ⟨hp, hCc⟩ := h1 o c hc1 ho
    have S := (hok1.dom.shape o c hc1).pos
    have S' := (hok'.dom.shape o c' hc').pos
    refine ⟨by omega, hCc.step hE hok1 hok' (fun t ht htl => ?_) hc1 hc' hout⟩
    rcases Nat.lt_or_ge t n with h | h
    · constructor <;> omega
    · exact hT t ht h htl o c hc1
  · obtain ⟨hp, hCc⟩ := h2 o c' hc' hge
    exact ⟨by omega, hCc⟩

/-- A step that opens no call, behind a call. -/
theorem ChainN.then {n : Nat} {s1 s' : GenSf TM} {T : Nat → Prop} (h1 : ChainN n s1)
    (hE : EJ s1.g.bo s1 s' T) (hok1 : StOK s1) (hok' : StOK s') (hn : n ≤ s1.g.bo) (hso : s'.soft = s1.soft)
    (hT : ∀ t, T t → n ≤ t → t < s1.g.bo → OwnLP s1 t) : ChainN n s' :=
  h1.seq (ChainN.ofSame hok1.softTop hso) hE hok1 hok' hn (SoftFr.of_same hok1.softLt hso) hT

/-- **(CHAIN) of the whole state behind a call**: from (CHAIN) before it, the clause of the post, the frame of the
edges, and targets that are `last` and `plain` of no call. -/
theorem Chain.ofN {s s' : GenSf TM} {T : Nat → Prop} (hC : Chain s) (hN : ChainN s.g.bo s')
    (hE : EJ s.g.bo s s' T) (hok : StOK s) (hok' : StOK s') (hso : SoftFr s s')
    (hT : ∀ t, T t → t < s.g.bo → OwnLP s t) : Chain s' := by
  intro o c' hc'
  rcases Nat.lt_or_ge o s.g.bo with hlt | hge
  · obtain ⟨c, hc, hout⟩ := hso o c' hlt hc'
    exact hC.step hE hok hok' hT hc hc' hout
  · exact (hN o c' hc' hge).2

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms Chain.outL
open Formalization.SkaModel.RunSpec in
#print axioms Chain.outP
open Formalization.SkaModel.RunSpec in
#print axioms EJh.noHome
open Formalization.SkaModel.RunSpec in
#print axioms Chain.step
open Formalization.SkaModel.RunSpec in
#print axioms ChainN.seq
open Formalization.SkaModel.RunSpec in
#print axioms Chain.ofN
