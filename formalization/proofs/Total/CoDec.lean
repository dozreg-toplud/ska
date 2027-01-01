import proofs.Total.CoView
import proofs.Total.KerfGraph

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The two views of `+coerce-lazy`, block by block (`CoerceMid` part (c), graph side)

`CoView.lean` passes the path clauses from the view of the walk `G` to the view behind `+coerce-lazy` `G'` under
the local facts `CoExt`, with `once` of `G'` a hypothesis.  This file gives both from the PIECES of the blocks,
still with no compiler in it.

A block `k ≠ 0` of the two views has the same parameters and the same end, and the bodies

    G  k :  fills EO ++ M ++ C        ++ Fl        ++ fills ES
    G' k :  Pn k     ++ M ++ CQ ++ C  ++ FQ ++ Fl

* `M`: the body of the block of the walk; `C`, `Fl`: the cell tests and the fills of the OLD requests of the call
  whose head the block is; `CQ`, `FQ`: those of the NEW requests (`+soft-ask` of `+coerce-lazy`);
* `EO`: the registers of the entries of the need at the block, `ES`: of the entries at the soft labels of the
  call whose head the block is; `Pn k`: the ops that `+coerce-lazy` puts in front of the block.

`CoDec` says: the registers `EO` are defined by `Pn k`; a cell test defines nothing and a new one reads a given
register, a destination of `Pn k` or a consed register that is there (`C k`); a fill reads nothing; a register of
`ES` is filled by a new request or the block hops, without arguments, to a block whose front defines it; with `ES`
non-empty the end of the block reads nothing; an op of `Pn k` reads a given register, a consed register that is
there or an earlier destination of `Pn k` (`RdP`); a front is at a block; the registers of the sure need are
defined by the front of `m`.  `C k r`: `r` is a register consed (`+whole-pre`) in front of ANOTHER block, there at
the entry of block `k`: nothing at block 0, what is `C` at the target of a jump is `C` at its source or a
destination of the front of its source, and a `C` register is a destination of a front.  `CoOnce` has the facts of the lists for `once`: the given
registers and the destinations of the fronts and of the new fills are distinct, and no old definition is one of
them.

* **`CoDec.ext`**: `CoExt G G' m sur giv (fun x r => r ∈ dsts (Pn x)) C`.
* **`CoDec.once`**: `once` of `G'` from `once` of `G`.
* **`gInv_coDec`**: `GInv` of `G` gives `GInv` of `G'`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.Opt (ReadAt)

/-! ## Lists -/

theorem app_cases {α : Type} {a b : List α} {i : Nat} {x : α} (h : (a ++ b)[i]? = some x) :
    a[i]? = some x ∨ ∃ j, i = a.length + j ∧ b[j]? = some x := by
  by_cases hi : i < a.length
  · rw [List.getElem?_append_left hi] at h
    exact Or.inl h
  · rw [List.getElem?_append_right (by omega)] at h
    exact Or.inr ⟨i - a.length, by omega, h⟩

theorem get_app_l {α : Type} {a : List α} (b : List α) {i : Nat} {x : α} (h : a[i]? = some x) :
    (a ++ b)[i]? = some x := by
  have hi : i < a.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hi]
  exact h

theorem get_app_r {α : Type} (a : List α) {b : List α} {j : Nat} {x : α} (h : b[j]? = some x) :
    (a ++ b)[a.length + j]? = some x := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact h

theorem get_lt {α : Type} {a : List α} {i : Nat} {x : α} (h : a[i]? = some x) : i < a.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem dsts_fill (l : List Nat) : dsts (fillOps l) = l := dsts_imms l

theorem dsts_none {l : List Pole} (h : ∀ op ∈ l, aliasDst op = none) : dsts l = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun r hr => ?_
  obtain ⟨op, hop, hd⟩ := List.mem_filterMap.mp hr
  rw [h op hop] at hd
  cases hd

theorem dsts_take_all {p q : List Pole} {i : Nat} {r : Nat} (hi : p.length ≤ i) (h : r ∈ dsts p) :
    r ∈ dsts ((p ++ q).take i) :=
  mem_dsts_take_append.2 (Or.inl (by rw [List.take_of_length_le hi]; exact h))

/-- A read in a segment that two bodies share: it is a read of the first body, and what the first body defines
before it the second defines before it, if the second defines in front of the segment what the first does. -/
theorem read_seg {par : List Nat} {fin : Termin} (A X B A' B' : List Pole) {j r : Nat} {op : Pole}
    (hop : X[j]? = some op) (hr : r ∈ aliasReads op) (hA : ∀ r' ∈ dsts A, r' ∈ dsts A') :
    ReadAt ⟨par, A ++ (X ++ B), fin⟩ (A.length + j) r ∧
      ∀ r', r' ∈ dsts ((A ++ (X ++ B)).take (A.length + j)) →
        r' ∈ dsts ((A' ++ (X ++ B')).take (A'.length + j)) := by
  have hj : j < X.length := get_lt hop
  refine ⟨readAt_iff.2 (Or.inl ⟨op, get_app_r A (get_app_l B hop), hr⟩), fun r' h' => ?_⟩
  rcases mem_dsts_take_append.1 h' with h1 | h1
  · exact dsts_take_all (Nat.le_add_right _ _) (hA r' (mem_dsts_take h1))
  · rw [Nat.add_sub_cancel_left] at h1
    rcases mem_dsts_take_append.1 h1 with h2 | h2
    · refine mem_dsts_take_append.2 (Or.inr ?_)
      rw [Nat.add_sub_cancel_left]
      exact mem_dsts_take_append.2 (Or.inl h2)
    · have e : j - X.length = 0 := by omega
      rw [e] at h2
      cases h2

/-! ## The pieces -/

/-- The pieces of a block of the two views (see the head of the file). -/
structure CoPc where
  EO : List Nat
  ES : List Nat
  M : List Pole
  C : List Pole
  CQ : List Pole
  Fl : List Pole
  FQ : List Pole

/-- The body in the view of the walk. -/
def CoPc.old (p : CoPc) : List Pole := fillOps p.EO ++ (p.M ++ (p.C ++ (p.Fl ++ fillOps p.ES)))

/-- The body in the view behind `+coerce-lazy`, with the front `P`. -/
def CoPc.new (p : CoPc) (P : List Pole) : List Pole := P ++ (p.M ++ (p.CQ ++ (p.C ++ (p.FQ ++ p.Fl))))

theorem mem_dsts_old {p : CoPc} {r : Nat} :
    r ∈ dsts p.old ↔ r ∈ p.EO ∨ r ∈ dsts p.M ∨ r ∈ dsts p.C ∨ r ∈ dsts p.Fl ∨ r ∈ p.ES := by
  simp only [CoPc.old, dsts_append, List.mem_append, dsts_fill]

theorem mem_dsts_new {p : CoPc} {P : List Pole} {r : Nat} :
    r ∈ dsts (p.new P) ↔ r ∈ dsts P ∨ r ∈ dsts p.M ∨ r ∈ dsts p.CQ ∨ r ∈ dsts p.C ∨ r ∈ dsts p.FQ ∨ r ∈ dsts p.Fl := by
  simp only [CoPc.new, dsts_append, List.mem_append]

/-- **The two views, block by block.** -/
structure CoDec (G G' : BG) (m : Nat) (sur giv : List Nat) (Pn : Nat → List Pole) (pc : Nat → CoPc)
    (C : Nat → Nat → Prop) : Prop where
  g0 : G 0 = some ⟨[], fillOps sur, Termin.hop ⟨[], m⟩⟩
  g0' : G' 0 = some ⟨[], fillOps giv, Termin.hop ⟨[], m⟩⟩
  dec : ∀ k, k ≠ 0 → ∀ b', G' k = some b' →
    G k = some ⟨b'.par, (pc k).old, b'.fin⟩ ∧ b'.body = (pc k).new (Pn k)
  dec' : ∀ k, k ≠ 0 → ∀ b, G k = some b → ∃ b', G' k = some b'
  eo : ∀ k, ∀ r ∈ (pc k).EO, r ∈ dsts (Pn k)
  c : ∀ k, ∀ op ∈ (pc k).C, aliasDst op = none
  cq : ∀ k, ∀ op ∈ (pc k).CQ, aliasDst op = none ∧ ∀ r ∈ aliasReads op, r ∈ giv ∨ r ∈ dsts (Pn k) ∨ C k r
  fl : ∀ k, ∀ op ∈ (pc k).Fl, aliasReads op = []
  fq : ∀ k, ∀ op ∈ (pc k).FQ, aliasReads op = []
  es : ∀ k b', G' k = some b' → ∀ r ∈ (pc k).ES,
    r ∈ dsts (pc k).FQ ∨ ∃ t, b'.fin = Termin.hop ⟨[], t⟩ ∧ r ∈ dsts (Pn t)
  esf : ∀ k b', G' k = some b' → (pc k).ES ≠ [] → finRegs b'.fin = []
  rd : ∀ k, RdP (fun r => r ∈ giv ∨ C k r) (Pn k)
  blk : ∀ k r, r ∈ dsts (Pn k) → k ≠ 0 ∧ ∃ b', G' k = some b'
  sure : ∀ r ∈ sur, r ∈ dsts (Pn m)
  /-- no consed register is there at the entry of block 0 -/
  cent : ∀ r, ¬ C 0 r
  /-- a consed register that is there at the target of a jump is there at the entry of its source, or the front of
  the source defines it -/
  cedge : ∀ x b' j, GFrom G' 0 x → G' x = some b' → j ∈ getJmps b'.fin → ∀ r, C j.there r →
    C x r ∨ r ∈ dsts (Pn x)
  /-- a consed register is a destination of a front -/
  cdef : ∀ x r, C x r → ∃ k, r ∈ dsts (Pn k)

variable {G G' : BG} {m : Nat} {sur giv : List Nat} {Pn : Nat → List Pole} {pc : Nat → CoPc} {C : Nat → Nat → Prop}

/-- **The local facts of `CoView.lean` from the pieces.** -/
theorem CoDec.ext (D : CoDec G G' m sur giv Pn pc C) :
    CoExt G G' m sur giv (fun x r => r ∈ dsts (Pn x)) C := by
  have front : ∀ x r, r ∈ dsts (Pn x) → ∃ b', G' x = some b' ∧ r ∈ blockDefs b' := fun x r hr => by
    obtain ⟨hx, b', hb'⟩ := D.blk x r hr
    refine ⟨b', hb', List.mem_append_right _ ?_⟩
    rw [(D.dec x hx b' hb').2]
    exact mem_dsts_new.2 (Or.inl hr)
  refine ⟨D.g0, D.g0', fun k hk b' hb' => ⟨_, (D.dec k hk b' hb').1, rfl, rfl⟩, D.dec', ?_, ?_, D.sure,
    front, D.cent, fun x b' j hx hb' hj r hr => ?_, fun x r hr => ?_⟩
  rotate_left 2
  · -- cedge
    rcases D.cedge x b' j hx hb' hj r hr with c | c
    · exact Or.inl c
    · obtain ⟨b2, hb2, hd⟩ := front x r c
      rw [hb'] at hb2
      cases hb2
      exact Or.inr hd
  · -- cdef
    obtain ⟨k, hk⟩ := D.cdef x r hr
    obtain ⟨b2, hb2, hd⟩ := front k r hk
    exact ⟨k, b2, hb2, hd⟩
  · -- read
    intro x hx b b' hb hb' i r hr
    obtain ⟨hG, hbody⟩ := D.dec x hx b' hb'
    rw [hb] at hG
    cases hG
    have hfront : ∀ r', r' ∈ dsts (Pn x) → (Pn x).length ≤ i → r' ∈ (b'.body.take i).filterMap aliasDst :=
      fun r' h' hi => by
        rw [hbody]
        exact dsts_take_all hi h'
    rcases readAt_iff.1 hr with ⟨op, hop, hro⟩ | ⟨hi, hrf⟩
    · rw [hbody] at hop
      rcases app_cases hop with h1 | ⟨j1, e1, h1⟩
      · -- an op of the front
        rcases (D.rd x).get i op h1 r hro with (c | c) | c
        · exact Or.inl c
        · exact Or.inr (Or.inr (Or.inl c))
        · refine Or.inr (Or.inl ?_)
          rw [hbody]
          exact mem_dsts_take_append.2 (Or.inl c)
      · rcases app_cases h1 with h2 | ⟨j2, e2, h2⟩
        · -- an op of the body of the walk
          obtain ⟨ra, rb⟩ := read_seg (par := b'.par) (fin := b'.fin) (fillOps (pc x).EO) (pc x).M
            ((pc x).C ++ ((pc x).Fl ++ fillOps (pc x).ES)) (Pn x)
            ((pc x).CQ ++ ((pc x).C ++ ((pc x).FQ ++ (pc x).Fl))) h2 hro
            (fun r' h' => by rw [dsts_fill] at h'; exact D.eo x r' h')
          refine Or.inr (Or.inr (Or.inr ⟨_, ra, fun r' h' => ?_, fun r' h' => hfront r' h' (by omega)⟩))
          rw [hbody, e1]
          exact rb r' h'
        · rcases app_cases h2 with h3 | ⟨j3, e3, h3⟩
          · -- a new cell test
            rcases ((D.cq x) op (List.mem_of_getElem? h3)).2 r hro with c | c | c
            · exact Or.inl c
            · exact Or.inr (Or.inl (hfront r c (by omega)))
            · exact Or.inr (Or.inr (Or.inl c))
          · rcases app_cases h3 with h4 | ⟨j4, e4, h4⟩
            · -- an old cell test
              obtain ⟨ra, rb⟩ := read_seg (par := b'.par) (fin := b'.fin) (fillOps (pc x).EO ++ (pc x).M) (pc x).C
                ((pc x).Fl ++ fillOps (pc x).ES) (Pn x ++ ((pc x).M ++ (pc x).CQ)) ((pc x).FQ ++ (pc x).Fl) h4 hro
                (fun r' h' => by
                  rw [dsts_append, List.mem_append] at h'
                  rw [dsts_append, dsts_append, List.mem_append, List.mem_append]
                  rcases h' with h' | h'
                  · rw [dsts_fill] at h'; exact Or.inl (D.eo x r' h')
                  · exact Or.inr (Or.inl h'))
              have eo : (pc x).old = (fillOps (pc x).EO ++ (pc x).M) ++ ((pc x).C ++ ((pc x).Fl ++ fillOps (pc x).ES)) := by
                simp [CoPc.old, List.append_assoc]
              have en : (pc x).new (Pn x) =
                  (Pn x ++ ((pc x).M ++ (pc x).CQ)) ++ ((pc x).C ++ ((pc x).FQ ++ (pc x).Fl)) := by
                simp [CoPc.new, List.append_assoc]
              have ei : i = (Pn x ++ ((pc x).M ++ (pc x).CQ)).length + j3 := by
                simp only [List.length_append]; omega
              refine Or.inr (Or.inr (Or.inr ⟨(fillOps (pc x).EO ++ (pc x).M).length + j3, ?_, fun r' h' => ?_,
                fun r' h' => hfront r' h' (by omega)⟩))
              · rw [eo]; exact ra
              · rw [hbody, en, ei]
                rw [eo] at h'
                exact rb r' h'
            · rcases app_cases h4 with h5 | ⟨j5, e5, h5⟩
              · rw [D.fq x op (List.mem_of_getElem? h5)] at hro
                cases hro
              · rw [D.fl x op (List.mem_of_getElem? h5)] at hro
                cases hro
    · -- the end
      refine Or.inr (Or.inr (Or.inr ⟨(pc x).old.length, readAt_iff.2 (Or.inr ⟨rfl, hrf⟩), fun r' h' => ?_,
        fun r' h' => hfront r' h' (by rw [hi, hbody]; simp [CoPc.new])⟩))
      have h'' : r' ∈ dsts (pc x).old := mem_dsts_take h'
      have tgt : r' ∈ dsts ((pc x).new (Pn x)) → r' ∈ (b'.body.take i).filterMap aliasDst := fun h => by
        rw [hi, List.take_length, hbody]
        exact h
      rcases mem_dsts_old.1 h'' with c | c | c | c | c
      · exact tgt (mem_dsts_new.2 (Or.inl (D.eo x r' c)))
      · exact tgt (mem_dsts_new.2 (Or.inr (Or.inl c)))
      · rw [dsts_none (D.c x)] at c
        cases c
      · exact tgt (mem_dsts_new.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c))))))
      · have hne : (pc x).ES ≠ [] := fun e => by rw [e] at c; cases c
        rw [D.esf x b' hb' hne] at hrf
        cases hrf
  · -- defs
    intro x hx b b' hb hb' r hr
    obtain ⟨hG, hbody⟩ := D.dec x hx b' hb'
    rw [hb] at hG
    cases hG
    have tgt : r ∈ dsts ((pc x).new (Pn x)) → r ∈ blockDefs b' := fun h =>
      List.mem_append_right _ (by rw [hbody]; exact h)
    rcases List.mem_append.1 hr with c | c
    · exact Or.inl (List.mem_append_left _ c)
    · rcases mem_dsts_old.1 c with c | c | c | c | c
      · exact Or.inl (tgt (mem_dsts_new.2 (Or.inl (D.eo x r c))))
      · exact Or.inl (tgt (mem_dsts_new.2 (Or.inr (Or.inl c))))
      · rw [dsts_none (D.c x)] at c
        cases c
      · exact Or.inl (tgt (mem_dsts_new.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c)))))))
      · rcases D.es x b' hb' r c with c | ⟨t, ht, c⟩
        · exact Or.inl (tgt (mem_dsts_new.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c)))))))
        · exact Or.inr ⟨t, ht, c⟩

/-! ## `once` -/

/-- **The facts of the lists for `once`.** -/
structure CoOnce (G' : BG) (giv : List Nat) (Pn : Nat → List Pole) (pc : Nat → CoPc) : Prop where
  /-- the given registers are distinct -/
  gnd : giv.Nodup
  /-- no front and no new fill defines a given register -/
  newg : ∀ r ∈ giv, ∀ k, r ∉ dsts (Pn k ++ (pc k).FQ)
  /-- the front and the new fills of a block define a register once -/
  one : ∀ k, (dsts (Pn k ++ (pc k).FQ)).Nodup
  /-- the fronts and the new fills of two blocks define different registers -/
  apart : ∀ k k', k ≠ k' → ∀ r ∈ dsts (Pn k ++ (pc k).FQ), r ∉ dsts (Pn k' ++ (pc k').FQ)
  /-- an old definition (a parameter, an op of the walk, an old fill) is no given register and no destination of
  a front or of a new fill -/
  oldn : ∀ k b', k ≠ 0 → G' k = some b' → ∀ r ∈ b'.par ++ (dsts (pc k).M ++ dsts (pc k).Fl),
    r ∉ giv ∧ ∀ k', r ∉ dsts (Pn k' ++ (pc k').FQ)

/-- The place in the body behind `+coerce-lazy` of the op `w` of the front and the new fills. -/
def coFwd (p : CoPc) (P : List Pole) (w : Nat) : Nat :=
  if w < P.length then w else w + (p.M.length + (p.CQ.length + p.C.length))

/-- The place behind `+coerce-lazy` of an old place. -/
def coBack (p : CoPc) (P : List Pole) : Option Nat → Option Nat
  | none => none
  | some i0 =>
    if i0 < (fillOps p.EO).length + p.M.length then some (i0 - (fillOps p.EO).length + P.length)
    else some (i0 - ((fillOps p.EO).length + (p.M.length + p.C.length)) +
      (P.length + (p.M.length + (p.CQ.length + (p.C.length + p.FQ.length)))))

/-- **A place of `G'` that defines `r`**: of a given register in block 0; of the front or the new fills; or an
old place, which is a place of `G`. -/
theorem CoDec.site (D : CoDec G G' m sur giv Pn pc C) {r : Nat} {s : Nat × Option Nat} (h : GDefSite G' r s) :
    (s.1 = 0 ∧ ∃ i, s.2 = some i ∧ giv[i]? = some r) ∨
    (s.1 ≠ 0 ∧ ∃ w op, (Pn s.1 ++ (pc s.1).FQ)[w]? = some op ∧ aliasDst op = some r ∧
      s.2 = some (coFwd (pc s.1) (Pn s.1) w)) ∨
    (s.1 ≠ 0 ∧ (∃ b', G' s.1 = some b' ∧ r ∈ b'.par ++ (dsts (pc s.1).M ++ dsts (pc s.1).Fl)) ∧
      ∃ t0, GDefSite G r (s.1, t0) ∧ s.2 = coBack (pc s.1) (Pn s.1) t0) := by
  obtain ⟨k, t⟩ := s
  by_cases hk : k = 0
  · subst hk
    refine Or.inl ⟨rfl, ?_⟩
    cases t with
    | none =>
      obtain ⟨b, hb, hr⟩ := h
      rw [D.g0'] at hb
      cases hb
      cases hr
    | some i =>
      obtain ⟨b, op, hb, hop, hd⟩ := h
      rw [D.g0'] at hb
      cases hb
      have hop' : (giv.map fun x => Pole.imm (A 0) x)[i]? = some op := hop
      rw [List.getElem?_map] at hop'
      cases hg : giv[i]? with
      | none => rw [hg] at hop'; cases hop'
      | some x =>
        rw [hg] at hop'
        cases hop'
        cases hd
        exact ⟨i, rfl, hg⟩
  · refine Or.inr ?_
    cases t with
    | none =>
      obtain ⟨b', hb', hr⟩ := h
      exact Or.inr ⟨hk, ⟨b', hb', List.mem_append_left _ hr⟩, none, ⟨_, (D.dec k hk b' hb').1, hr⟩, rfl⟩
    | some i =>
      obtain ⟨b', op, hb', hop, hd⟩ := h
      obtain ⟨hG, hbody⟩ := D.dec k hk b' hb'
      rw [hbody] at hop
      rcases app_cases hop with h1 | ⟨j1, e1, h1⟩
      · -- the front
        refine Or.inl ⟨hk, i, op, get_app_l _ h1, hd, ?_⟩
        show some i = some (coFwd (pc k) (Pn k) i)
        rw [coFwd, ite_eq_left (get_lt h1)]
      · rcases app_cases h1 with h2 | ⟨j2, e2, h2⟩
        · -- the body of the walk
          refine Or.inr ⟨hk, ⟨b', hb', List.mem_append_right _ (List.mem_append_left _ (site_dsts h2 hd))⟩,
            some ((fillOps (pc k).EO).length + j1), ⟨_, op, hG, get_app_r _ (get_app_l _ h2), hd⟩, ?_⟩
          show some i = coBack (pc k) (Pn k) (some ((fillOps (pc k).EO).length + j1))
          have := get_lt h2
          rw [coBack, ite_eq_left (by omega)]
          congr 1
          omega
        · rcases app_cases h2 with h3 | ⟨j3, e3, h3⟩
          · rw [(D.cq k op (List.mem_of_getElem? h3)).1] at hd
            cases hd
          · rcases app_cases h3 with h4 | ⟨j4, e4, h4⟩
            · rw [D.c k op (List.mem_of_getElem? h4)] at hd
              cases hd
            · rcases app_cases h4 with h5 | ⟨j5, e5, h5⟩
              · -- a new fill
                refine Or.inl ⟨hk, (Pn k).length + j4, op, get_app_r _ h5, hd, ?_⟩
                show some i = some (coFwd (pc k) (Pn k) ((Pn k).length + j4))
                rw [coFwd, ite_eq_right (by omega)]
                congr 1
                omega
              · -- an old fill
                refine Or.inr ⟨hk, ⟨b', hb', List.mem_append_right _ (List.mem_append_right _ (site_dsts h5 hd))⟩,
                  some ((fillOps (pc k).EO).length + ((pc k).M.length + ((pc k).C.length + j5))),
                  ⟨_, op, hG, get_app_r _ (get_app_r _ (get_app_r _ (get_app_l _ h5))), hd⟩, ?_⟩
                show some i = coBack (pc k) (Pn k) _
                rw [coBack, ite_eq_right (by omega)]
                congr 1
                omega

/-- **`once` of the view behind `+coerce-lazy`.** -/
theorem CoDec.once (D : CoDec G G' m sur giv Pn pc C) (O : CoOnce G' giv Pn pc) (hG : GInv (fun _ => False) G 0) :
    ∀ r s s', GFrom G' 0 s.1 → GDefSite G' r s → GFrom G' 0 s'.1 → GDefSite G' r s' → s = s' := by
  intro r s s' hf hs hf' hs'
  have X := D.ext
  obtain ⟨k, t⟩ := s
  obtain ⟨k', t'⟩ := s'
  have inW : ∀ {k : Nat} {w : Nat} {op : Pole}, (Pn k ++ (pc k).FQ)[w]? = some op → aliasDst op = some r →
      r ∈ dsts (Pn k ++ (pc k).FQ) := fun h hd => site_dsts h hd
  rcases D.site hs with ⟨h0, i, ht, hi⟩ | ⟨hk, w, op, hw, hd, ht⟩ | ⟨hk, ⟨b', hb', hold⟩, t0, hg, ht⟩
  · have h0' : k = 0 := h0
    have ht' : t = some i := ht
    subst h0'; subst ht'
    rcases D.site hs' with ⟨h0', i', ht', hi'⟩ | ⟨hk', w', op', hw', hd', ht'⟩ | ⟨hk', ⟨b2, hb2, hold'⟩, t0', hg', ht'⟩
    · have h0'' : k' = 0 := h0'
      have ht'' : t' = some i' := ht'
      subst h0''; subst ht''
      rw [nodup_idx O.gnd i i' r hi hi']
    · exact absurd (inW hw' hd') (O.newg r (List.mem_of_getElem? hi) k')
    · exact absurd (List.mem_of_getElem? hi) (O.oldn k' b2 hk' hb2 r hold').1
  · have ht0 : t = some (coFwd (pc k) (Pn k) w) := ht
    rcases D.site hs' with ⟨h0', i', ht', hi'⟩ | ⟨hk', w', op', hw', hd', ht'⟩ | ⟨hk', ⟨b2, hb2, hold'⟩, t0', hg', ht'⟩
    · exact absurd (inW hw hd) (O.newg r (List.mem_of_getElem? hi') k)
    · have ht0' : t' = some (coFwd (pc k') (Pn k') w') := ht'
      have ek : k = k' := Classical.byContradiction fun hne =>
        O.apart k k' hne r (inW hw hd) (inW hw' hd')
      subst ek
      have ew : w = w' := dsts_index (O.one k) hw hw' hd hd'
      rw [ht0, ht0', ew]
    · exact absurd (inW hw hd) ((O.oldn k' b2 hk' hb2 r hold').2 k)
  · have ht0 : t = coBack (pc k) (Pn k) t0 := ht
    rcases D.site hs' with ⟨h0', i', ht', hi'⟩ | ⟨hk', w', op', hw', hd', ht'⟩ | ⟨hk', ⟨b2, hb2, hold'⟩, t0', hg', ht'⟩
    · exact absurd (List.mem_of_getElem? hi') (O.oldn k b' hk hb' r hold).1
    · exact absurd (inW hw' hd') ((O.oldn k b' hk hb' r hold).2 k')
    · have ht0' : t' = coBack (pc k') (Pn k') t0' := ht'
      have e := hG.once r (k, t0) (k', t0') (X.reach hf) hg (X.reach hf') hg'
      cases e
      rw [ht0, ht0']

/-- **The path clauses behind `+coerce-lazy` from the pieces.** -/
theorem gInv_coDec (D : CoDec G G' m sur giv Pn pc C) (O : CoOnce G' giv Pn pc) (hG : GInv (fun _ => False) G 0) :
    GInv (fun _ => False) G' 0 :=
  gInv_co D.ext hG (D.once O hG)

end Formalization.SkaModel.Total
