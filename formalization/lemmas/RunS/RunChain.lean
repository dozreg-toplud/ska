import lemmas.RunS.RunEpiBorn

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
* `Chain.born`: (CHAIN) behind the birth of a call (`bornS`).

NO LAW CARRIES THE CLAUSE YET: the field `chain` of the posts is the next step (RESUME FABLE-40). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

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

/-- **(CHAIN) of an old call behind a step** with the frame of the edges toward targets that are `last` and
`plain` of no call of the state before.  The call was open at the same block; where it goes on is an old
label. -/
theorem Chain.step {s s' : GenSf TM} {T : Nat → Prop} (hC : Chain s) (hE : EJ s.g.bo s s' T) (hok : StOK s)
    (hok' : StOK s') (hT : ∀ t, T t → t < s.g.bo → OwnLP s t) {o : Nat} {c c' : SoftCall}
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
  have hCc := hC o c hc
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
        · exact absurd rfl (hT _ hTt hlt o c hc).1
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
        · exact absurd rfl (hT _ hTt hlt o c hc).2
      | some c0 =>
        rcases H.home u _ c0 hu hf he with ⟨hge, _⟩ | ⟨_, he0⟩
        · omega
        · have e0 : c0 = c.last := hCc.2 c0 he0
          subst e0
          exact absurd hf (H.noHome hok' eL u hu)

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

/-! ## (CHAIN) behind a birth -/

section
variable (s1 : GenSf TM) (B : Blob) (c : SoftCall) (region : List Nat)

/-- **(CHAIN) behind the birth of a call**: the targets of the block of the call and where the call goes on are
old labels that are `last` and `plain` of no open call. -/
theorem Chain.born (hok : StOK s1) (hok' : StOK (bornS s1 B c region)) (hC : Chain s1)
    (hB : ∀ t ∈ finTargets B.fin, t < s1.g.bo ∧ OwnLP s1 t)
    (hout : c.kin ≠ 1 → c.out < s1.g.bo ∧ OwnLP s1 c.out) : Chain (bornS s1 B c region) := by
  have hE : EJ s1.g.bo s1 (bornS s1 B c region) (fun t => t ∈ finTargets B.fin ∨ (c.kin ≠ 1 ∧ t = c.out)) :=
    EJ.born s1 B c region hok (fun t ht => Or.inr (Or.inl ht)) (fun hk => Or.inr (Or.inr ⟨hk, rfl⟩))
  have hT : ∀ t, (t ∈ finTargets B.fin ∨ (c.kin ≠ 1 ∧ t = c.out)) → t < s1.g.bo → OwnLP s1 t := by
    intro t ht _
    rcases ht with ht | ⟨hk, rfl⟩
    · exact (hB t ht).2
    · exact (hout hk).2
  intro o c' hc'
  have hlt : o < s1.g.bo + 5 := hok'.key_lt hc'
  by_cases h2 : o = s1.g.bo + 2
  · -- the call just born
    subst h2
    have S' := hok'.dom.shape _ c' hc'
    have el : c'.last = s1.g.bo + 1 := by have := S'.pos; omega
    have ep : c'.plain = s1.g.bo := by have := S'.pos; omega
    have hsrc : ∀ u t, Edge (bornS s1 B c region) u t → s1.g.bo ≤ t → s1.g.bo ≤ u := by
      intro u t he ht
      rcases Nat.lt_or_ge u s1.g.bo with hu | hu
      · exfalso
        have e1 : HoonMap.get (unpM (bornS s1 B c region).g) u = HoonMap.get (unpM s1.g) u := by
          rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have e2 : HoonMap.get (bornS s1 B c region).soft u = HoonMap.get s1.soft u := by
          rw [bornS_soft, if_neg (by omega), if_neg (by omega)]
        have he0 : Edge s1 u t := by
          unfold Edge at he ⊢
          rw [e1, e2] at he
          exact he
        have := (Edge.lt hok he0).2
        omega
      · exact hu
    have hul : ∀ u t, Edge (bornS s1 B c region) u t → u < s1.g.bo + 5 := fun u t he =>
      (Edge.lt hok' he).1
    constructor
    · intro u he
      rw [el] at he
      have h1 := hsrc u _ he (by omega)
      have h5 := hul u _ he
      by_cases u3 : u = s1.g.bo + 3
      · subst u3
        have := edge_born_head s1 B c region hok he
        omega
      by_cases u1 : u = s1.g.bo + 1
      · subst u1
        have := edge_born_last s1 B c region hok he
        omega
      by_cases u0 : u = s1.g.bo
      · subst u0
        have := (hB _ (edge_born_plain s1 B c region he)).1
        omega
      by_cases u4 : u = s1.g.bo + 4
      · exfalso
        subst u4
        rcases he.targ with ⟨b, hb, _⟩ | ⟨c2, hc2, _, _⟩
        · rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hb
          rw [get_unpM] at hb
          cases hg : HoonMap.get s1.g.blocks (s1.g.bo + 4) with
          | none => rw [hg] at hb; cases hb
          | some b0 =>
            have := (hok.lab _ b0 hg).1
            omega
        · rw [bornS_soft, if_neg (by omega), if_neg (by omega), hok.soft_none (by omega)] at hc2
          cases hc2
      omega
    · intro u he
      rw [ep] at he
      rw [el]
      have h1 := hsrc u _ he (Nat.le_refl _)
      have h5 := hul u _ he
      by_cases u3 : u = s1.g.bo + 3
      · subst u3
        have := edge_born_head s1 B c region hok he
        omega
      by_cases u2 : u = s1.g.bo + 2
      · subst u2
        rcases edge_born_bond s1 B c region he with e | ⟨hk, e⟩
        · omega
        · have := (hout hk).1
          omega
      by_cases u0 : u = s1.g.bo
      · subst u0
        have := (hB _ (edge_born_plain s1 B c region he)).1
        omega
      by_cases u4 : u = s1.g.bo + 4
      · exfalso
        subst u4
        rcases he.targ with ⟨b, hb, _⟩ | ⟨c2, hc2, _, _⟩
        · rw [bornS_unpM, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hb
          rw [get_unpM] at hb
          cases hg : HoonMap.get s1.g.blocks (s1.g.bo + 4) with
          | none => rw [hg] at hb; cases hb
          | some b0 =>
            have := (hok.lab _ b0 hg).1
            omega
        · rw [bornS_soft, if_neg (by omega), if_neg (by omega), hok.soft_none (by omega)] at hc2
          cases hc2
      omega
  · -- an old call
    have hc0 : HoonMap.get s1.soft o = some c' := by
      have h := hc'
      rw [bornS_soft, if_neg h2] at h
      by_cases h0 : o = s1.g.bo
      · rw [if_pos h0] at h; cases h
      · rw [if_neg h0] at h; exact h
    exact hC.step hE hok hok' hT hc0 hc' (fun hk => hok.soft.out o c' hc0 hk)

end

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
#print axioms Chain.born
