import proofs.Link.Hoon.TreapSet
import proofs.Link.Support.SecondFactBase
import proofs.Link.Molds.Bell
import proofs.Link.Molds.Nomm
import proofs.Link.Molds.Jmp
import proofs.Sound.Analysis.Analysis

/-!
# The nouns of the parts of the compiler's state are injective

The state bridge reads a state off its noun; that is a function only where the encoders are injective.  This file
has the injectivity of every encoder that the molds `long-ska`, `comp-cache` and `state-0` are built from:

* **maps and sets at `Compiler.FinMap`** (the `Treap` instance whose nouns are proved to be the Hoon's treaps,
  `proofs/Link/Hoon/TreapKey.lean`): `toNoun_pairs` (two maps with one noun have the same pairs up to the layouts
  of their values), `toNoun_inj'`, `setNoun_inj`, `toNoun_of_none`, `toNoun_empty`, `setNoun_empty`;
* **`Nomm.toNoun`** (`nomm_inj`), **`NeedOrd.toNoun`** (`NeedOrd.toNoun_inj_iff` of `proofs/Link/Support/SecondFactBase.lean`),
  **`Blob.toNoun`** (`blob_inj`, by a decoder that undoes it), **`Straight.toNoun`** at `TreapMap mugF`
  (`straight_inj`), **`FDatum.toNoun`** and **`memoNoun`** (`fdatum_inj`, `memo_inj`).

The proofs are here and import only the files that this file names.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace State

open Nock Hoon SkaModel SkaModel.Ana Compiler

/-! ## Units -/

theorem unitNoun_id_inj {a b : Option Noun} (h : unitNoun (fun x => x) a = unitNoun (fun x => x) b) : a = b := by
  cases a <;> cases b <;> simp_all [unitNoun]

theorem unitNoun_inj_of {α : Type} {f : α → Noun} (hf : ∀ a b, f a = f b → a = b) {a b : Option α}
    (h : unitNoun f a = unitNoun f b) : a = b := by
  cases a <;> cases b <;> simp_all [unitNoun]
  exact hf _ _ h

/-! ## `nomm` -/

theorem EvVal.toNoun_inj : ∀ {a b : EvVal}, a.toNoun = b.toNoun → a = b := by
  intro a
  induction a with
  | konst n => intro b h; cases b <;> simp [EvVal.toNoun] at h ⊢; exact h
  | rest n => intro b h; cases b <;> simp [EvVal.toNoun] at h ⊢; exact h
  | pair x y ihx ihy => intro b h; cases b <;> simp [EvVal.toNoun] at h ⊢; exact ⟨ihx h.1, ihy h.2⟩

theorem nomm_inj : ∀ {a b : Nomm}, a.toNoun = b.toNoun → a = b := by
  intro a
  induction a with
  | cons p q ihp ihq =>
    intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h
    · rw [ihp h.1, ihq h.2]
  | n0 p => intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢; exact h
  | n1 p => intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢; exact h
  | n2 p q i ihp ihq =>
    intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢
    refine ⟨ihp h.1, ihq h.2.1, ?_⟩
    refine unitNoun_inj_of (fun x y e => ?_) h.2.2
    obtain ⟨b1, k1, a1⟩ := x
    obtain ⟨b2, k2, a2⟩ := y
    simp only [Noun.cell.injEq] at e
    obtain ⟨s1, v1⟩ := a1
    obtain ⟨s2, v2⟩ := a2
    have es : s1 = s2 := Sock.toNoun_inj_iff.1 e.2.2.1
    have ev : v1 = v2 := unitNoun_inj_of (fun _ _ => EvVal.toNoun_inj) e.2.2.2
    rw [Bell.toNoun_inj_iff.1 e.1, unitNoun_id_inj e.2.1, es, ev]
  | n3 p ih => intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢; exact ih h
  | n4 p ih => intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢; exact ih h
  | n5 p q ihp ihq =>
    intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢
    exact ⟨ihp h.1, ihq h.2⟩
  | n6 p q r ihp ihq ihr =>
    intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢
    exact ⟨ihp h.1, ihq h.2.1, ihr h.2.2⟩
  | n7 p q ihp ihq =>
    intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢
    exact ⟨ihp h.1, ihq h.2⟩
  | n10 a v q ihv ihq =>
    intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢
    exact ⟨h.1.1, ihv h.1.2, ihq h.2⟩
  | n11s t q body ihq =>
    intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢
    exact ⟨h.1, ihq h.2.1, h.2.2⟩
  | n11d t hh q body ihh ihq =>
    intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢
    exact ⟨h.1.1, ihh h.1.2, ihq h.2.1, h.2.2⟩
  | n12 p q ihp ihq =>
    intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢
    exact ⟨ihp h.1, ihq h.2⟩
  | mean p bl q body k ihp ihq =>
    intro b h; cases b <;> simp [Nomm.toNoun, Nomm.toNoun_ne_atom, Nomm.atom_ne_toNoun, Tag.mean] at h ⊢
    exact ⟨ihp h.1, h.2.1, ihq h.2.2.1, h.2.2.2.1, unitNoun_id_inj h.2.2.2.2⟩

/-! ## The IR: decoders that undo the encoders -/

namespace Dec

/-- The atom of an atom, `0` of a cell. -/
def atomOf : Noun → Nat
  | Noun.atom n => n
  | _ => 0

/-- The head of a cell. -/
def hd : Noun → Noun
  | Noun.cell h _ => h
  | x => x

/-- The tail of a cell. -/
def tl : Noun → Noun
  | Noun.cell _ t => t
  | x => x

def listDec {α : Type} (f : Noun → α) : Noun → List α
  | Noun.cell h t => f h :: listDec f t
  | _ => []

theorem listDec_listNoun {α : Type} (f : Noun → α) (g : α → Noun) (h : ∀ x, f (g x) = x) :
    ∀ l : List α, listDec f (listNoun g l) = l
  | [] => rfl
  | x :: l => by simp [listNoun, listDec, h, listDec_listNoun f g h l]

def unitDec {α : Type} (f : Noun → α) : Noun → Option α
  | Noun.cell _ v => some (f v)
  | _ => Option.none

theorem unitDec_unitNoun {α : Type} (f : Noun → α) (g : α → Noun) (h : ∀ x, f (g x) = x) :
    ∀ u : Option α, unitDec f (unitNoun g u) = u
  | Option.none => rfl
  | Option.some x => by simp [unitNoun, unitDec, h]

def capeDec : Noun → Cape
  | Noun.atom 1 => Cape.no
  | Noun.cell h t => Cape.cell (capeDec h) (capeDec t)
  | _ => Cape.yes

theorem capeDec_toNoun : ∀ c : Cape, capeDec c.toNoun = c
  | Cape.yes => rfl
  | Cape.no => rfl
  | Cape.cell h t => by simp [Cape.toNoun, capeDec, capeDec_toNoun h, capeDec_toNoun t]

def sockDec : Noun → Sock
  | Noun.cell c d => Sock.mk (capeDec c) d
  | _ => Sock.void

theorem sockDec_toNoun : ∀ s : Sock, sockDec s.toNoun = s
  | Sock.void => rfl
  | Sock.mk c d => by simp [Sock.toNoun, sockDec, capeDec_toNoun]

def bellDec (n : Noun) : Bell := ⟨sockDec (hd n), tl n⟩

theorem bellDec_toNoun (b : Bell) : bellDec b.toNoun = b := by
  simp [bellDec, Bell.toNoun, hd, tl, sockDec_toNoun]

def ringDec (n : Noun) : Ring := ⟨listDec atomOf (hd n), atomOf (tl n)⟩

theorem ringDec_toNoun (r : Ring) : ringDec r.toNoun = r := by
  simp [ringDec, Ring.toNoun, hd, tl, atomOf, listDec_listNoun atomOf A (fun _ => rfl)]

def jmpDec (n : Noun) : Jmp := ⟨listDec (unitDec atomOf) (hd n), atomOf (tl n)⟩

theorem jmpDec_toNoun (j : Jmp) : jmpDec j.toNoun = j := by
  simp [jmpDec, Jmp.toNoun, hd, tl, atomOf,
    listDec_listNoun (unitDec atomOf) (unitNoun A) (unitDec_unitNoun atomOf A (fun _ => rfl))]

/-- The op of a noun, by its tag. -/
def poleDec (n : Noun) : Pole :=
  let t := atomOf (hd n)
  let r := tl n
  if t = Tag.imm then Pole.imm (hd r) (atomOf (tl r))
  else if t = Tag.mov then Pole.mov (atomOf (hd r)) (atomOf (tl r))
  else if t = Tag.inc then Pole.inc (atomOf (hd r)) (atomOf (tl r))
  else if t = Tag.con then Pole.con (atomOf (hd r)) (atomOf (hd (tl r))) (atomOf (tl (tl r)))
  else if t = Tag.hed then Pole.hed (atomOf (hd r)) (atomOf (tl r))
  else if t = Tag.tal then Pole.tal (atomOf (hd r)) (atomOf (tl r))
  else if t = Tag.cel then Pole.cel (atomOf r)
  else if t = Tag.lob then Pole.lob (atomOf r)
  else if t = Tag.equ then Pole.equ (atomOf (hd r)) (atomOf (tl r))
  else if t = Tag.hsp then Pole.hsp (atomOf (hd r)) (tl r)
  else if t = Tag.hse then Pole.hse (atomOf (hd r)) (tl r)
  else if t = Tag.hdp then Pole.hdp (atomOf (hd r)) (atomOf (hd (tl r))) (tl (tl r))
  else if t = Tag.hde then Pole.hde (atomOf (hd r)) (atomOf (hd (tl r))) (tl (tl r))
  else if t = Tag.hmp then Pole.hmp (bellDec (hd r)) (listDec atomOf (hd (tl r))) (tl (tl r))
  else if t = Tag.htp then Pole.htp ((traceTag? (atomOf (hd r))).getD TraceTag.hunk) (atomOf (hd (tl r))) (tl (tl r))
  else if t = Tag.hcp then Pole.hcp (hd r) (tl r)
  else if t = Tag.hte then Pole.hte
  else if t = Tag.spy then Pole.spy (atomOf (hd r)) (atomOf (hd (tl r))) (atomOf (tl (tl r)))
  else if t = Tag.nok then Pole.nok (atomOf (hd r)) (atomOf (hd (tl r))) (atomOf (tl (tl r)))
  else if t = Tag.cal then Pole.cal (bellDec (hd r)) (listDec atomOf (hd (tl r))) (atomOf (tl (tl r)))
  else if t = Tag.caf then Pole.caf (bellDec (hd r)) (listDec atomOf (hd (tl r)))
    (atomOf (hd (tl (tl r)))) (ringDec (tl (tl (tl r))))
  else if t = Tag.cam then Pole.cam (bellDec (hd r)) (listDec atomOf (hd (tl r)))
    (atomOf (hd (tl (tl r)))) (tl (tl (tl r)))
  else if t = Tag.csl then Pole.csl (bellDec (hd r)) (atomOf (hd (tl r))) (atomOf (tl (tl r)))
  else if t = Tag.csf then Pole.csf (bellDec (hd r)) (atomOf (hd (tl r))) (atomOf (hd (tl (tl r))))
    (ringDec (tl (tl (tl r))))
  else if t = Tag.csm then Pole.csm (bellDec (hd r)) (atomOf (hd (tl r))) (atomOf (hd (tl (tl r)))) (tl (tl (tl r)))
  else Pole.rtl (atomOf (hd r)) (atomOf (tl r))

theorem poleDec_toNoun (p : Pole) : poleDec p.toNoun = p := by
  have hl := listDec_listNoun atomOf A (fun _ => rfl)
  cases p <;> simp [poleDec, Pole.toNoun, hd, tl, atomOf, Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed,
    Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.htp, Tag.hcp,
    Tag.hte, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, Tag.rtl, bellDec_toNoun,
    ringDec_toNoun, hl, traceTag?_toNat]

/-- The shape of a product of a noun: `~` is one register, a cell is `[%c p q]`. -/
def retsDec : Noun → Rets
  | Noun.cell _ (Noun.cell p q) => Rets.pair (retsDec p) (retsDec q)
  | _ => Rets.one

theorem retsDec_toNoun : ∀ r : Rets, retsDec r.toNoun = r
  | Rets.one => rfl
  | Rets.pair p q => by simp [Rets.toNoun, retsDec, retsDec_toNoun p, retsDec_toNoun q]

theorem rets_inj {a b : Rets} (h : a.toNoun = b.toNoun) : a = b := by
  rw [← retsDec_toNoun a, h, retsDec_toNoun]

/-- The terminator of a noun, by its tag. -/
def terminDec (n : Noun) : Termin :=
  let t := atomOf (hd n)
  let r := tl n
  if t = Tag.clq then Termin.clq (atomOf (hd r)) (jmpDec (hd (tl r))) (jmpDec (tl (tl r)))
  else if t = Tag.eqq then Termin.eqq (atomOf (hd r)) (atomOf (hd (tl r))) (jmpDec (hd (tl (tl r))))
    (jmpDec (tl (tl (tl r))))
  else if t = Tag.brn then Termin.brn (atomOf (hd r)) (jmpDec (hd (tl r))) (jmpDec (tl (tl r)))
  else if t = Tag.brz then Termin.brz (atomOf (hd r)) (jmpDec (hd (tl r))) (jmpDec (tl (tl r)))
  else if t = Tag.hop then Termin.hop (jmpDec r)
  else if t = Tag.jmp then Termin.jmp (bellDec (hd r)) (listDec atomOf (tl r))
  else if t = Tag.jmf then Termin.jmf (bellDec (hd r)) (listDec atomOf (hd (tl r))) (ringDec (tl (tl r)))
  else if t = Tag.jsp then Termin.jsp (bellDec (hd r)) (atomOf (tl r))
  else if t = Tag.jsf then Termin.jsf (bellDec (hd r)) (atomOf (hd (tl r))) (ringDec (tl (tl r)))
  else if t = Tag.don then Termin.don (atomOf r)
  else if t = Tag.dox then Termin.dox (listDec atomOf (hd r)) (retsDec (tl r))
  else if t = Tag.bom then Termin.bom (unitDec atomOf r)
  else Termin.lti (atomOf (hd r)) (atomOf (hd (tl r))) (jmpDec (hd (tl (tl r)))) (jmpDec (tl (tl (tl r))))

theorem terminDec_toNoun (t : Termin) : terminDec t.toNoun = t := by
  have hl := listDec_listNoun atomOf A (fun _ => rfl)
  have hu := unitDec_unitNoun atomOf A (fun _ => rfl)
  cases t <;> simp [terminDec, Termin.toNoun, hd, tl, atomOf, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop,
    Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, bellDec_toNoun, ringDec_toNoun,
    jmpDec_toNoun, retsDec_toNoun, hl, hu]

def blobDec (n : Noun) : Blob := ⟨listDec atomOf (hd n), listDec poleDec (hd (tl n)), terminDec (tl (tl n))⟩

theorem blobDec_toNoun (b : Blob) : blobDec b.toNoun = b := by
  simp [blobDec, Blob.toNoun, hd, tl, listDec_listNoun atomOf A (fun _ => rfl),
    listDec_listNoun poleDec Pole.toNoun poleDec_toNoun, terminDec_toNoun]

end Dec

theorem blob_inj {a b : Blob} (h : a.toNoun = b.toNoun) : a = b := by
  rw [← Dec.blobDec_toNoun a, h, Dec.blobDec_toNoun]

/-! ## `straight` -/

theorem tr_toNoun_inj {ν : Type} {f : ν → Noun} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {a b : Compiler.Tr ν}, a.toNoun f = b.toNoun f → a = b
  | .nil, .nil, _ => rfl
  | .nil, .node _ _ _ _, h => by simp [Compiler.Tr.toNoun] at h
  | .node _ _ _ _, .nil, h => by simp [Compiler.Tr.toNoun] at h
  | .node k v l r, .node k' v' l' r', h => by
    simp only [Compiler.Tr.toNoun, Noun.cell.injEq, Noun.atom.injEq] at h
    obtain ⟨⟨rfl, hv⟩, hl, hr⟩ := h
    rw [hf _ _ hv, tr_toNoun_inj hf hl, tr_toNoun_inj hf hr]

/-- **`Straight.toNoun` is injective**. -/
theorem straight_inj {a b : Straight (TreapMap mugF)} (h : a.toNoun = b.toNoun) : a = b := by
  obtain ⟨na, ka, ba⟩ := a
  obtain ⟨nb, kb, bb⟩ := b
  simp only [Straight.toNoun, Noun.cell.injEq, Noun.atom.injEq] at h
  obtain ⟨h1, rfl, h3⟩ := h
  have hb : ba = bb := Subtype.ext (tr_toNoun_inj (fun x y e => blob_inj e) h3)
  rw [NeedOrd.toNoun_inj_iff.1 h1, hb]

/-! ## Maps and sets at `FinMap` -/

section FinMapInj

variable {κ ν ν' : Type} [TKey κ]

/-- Two maps with one noun, under two layouts of the values, have the same
pairs up to the layouts. -/
theorem toNoun_pairs {f : ν → Noun} {f' : ν' → Noun} {m : FinMap κ ν} {m' : FinMap κ ν'}
    (h : m.toNoun f = m'.toNoun f') (k : κ) : (m.1 k).map f = (m'.1 k).map f' := by
  have fwd : ∀ v, m.1 k = some v → ∃ v', m'.1 k = some v' ∧ f v = f' v' := by
    intro v hk
    have g := (FinMap.get_toNoun f m (TKey.enc k) (f v)).2 ⟨k, v, hk, rfl, rfl⟩
    rw [h] at g
    obtain ⟨k', v', h1, e1, e2⟩ := (FinMap.get_toNoun f' m' _ _).1 g
    rw [TKey.enc_inj _ _ e1]
    exact ⟨v', h1, e2⟩
  have bwd : ∀ v', m'.1 k = some v' → ∃ v, m.1 k = some v := by
    intro v' hk
    have g := (FinMap.get_toNoun f' m' (TKey.enc k) (f' v')).2 ⟨k, v', hk, rfl, rfl⟩
    rw [← h] at g
    obtain ⟨k', v, h1, e1, -⟩ := (FinMap.get_toNoun f m _ _).1 g
    rw [TKey.enc_inj _ _ e1]
    exact ⟨v, h1⟩
  cases e : m.1 k with
  | some v =>
    obtain ⟨v', h1, h2⟩ := fwd v e
    rw [h1]; simp [h2]
  | none =>
    cases e' : m'.1 k with
    | none => rfl
    | some v' =>
      obtain ⟨v, h1⟩ := bwd v' e'
      rw [e] at h1; cases h1

theorem toNoun_inj' {f : ν → Noun} (hf : ∀ a b, f a = f b → a = b) {m m' : FinMap κ ν}
    (h : m.toNoun f = m'.toNoun f) : m = m' := by
  apply Subtype.ext; funext k
  have := toNoun_pairs h k
  cases e : m.1 k <;> cases e' : m'.1 k <;> simp_all
  exact hf _ _ this

theorem setNoun_inj {m m' : FinMap κ Unit} (h : m.setNoun = m'.setNoun) : m = m' := by
  have h2 := congrArg toMap h
  rw [FinMap.toMap_setNoun, FinMap.toMap_setNoun] at h2
  exact toNoun_inj' (fun _ _ _ => rfl) h2

/-- The noun of a map with no pairs. -/
theorem toNoun_of_none {f : ν → Noun} {m : FinMap κ ν} (h : ∀ k, m.1 k = none) : m.toNoun f = A 0 := by
  unfold FinMap.toNoun
  generalize m.supp = L
  induction L with
  | nil => rfl
  | cons k L ih => simp only [List.foldl_cons, FinMap.step, h]; exact ih

theorem toNoun_empty (f : ν → Noun) : (Treap.empty : FinMap κ ν).toNoun f = A 0 :=
  toNoun_of_none (fun _ => rfl)

theorem setNoun_empty : (Treap.empty : FinMap κ Unit).setNoun = A 0 := by
  show FinMap.unMap ((Treap.empty : FinMap κ Unit).toNoun fun _ => A 0) = A 0
  rw [toNoun_empty]; rfl

end FinMapInj

/-! ## `datum`, `memo` -/

theorem fdatum_inj {a b : FDatum FinMap} (h : a.toNoun = b.toNoun) : a = b := by
  obtain ⟨c1, n1, l1, i1, s1, p1, m1, a1⟩ := a
  obtain ⟨c2, n2, l2, i2, s2, p2, m2, a2⟩ := b
  simp only [FDatum.toNoun, Noun.cell.injEq] at h
  obtain ⟨hc, hn, hl, hi, hs, ⟨hp, hm⟩, ha⟩ := h
  have hc' : c1 = c2 := setNoun_inj hc
  rw [hc', nomm_inj hn, Sock.toNoun_inj _ _ hl, Cape.toNoun_inj _ _ hi, Cape.toNoun_inj _ _ hs,
    Sock.toNoun_inj _ _ hp, hm, unitNoun_id_inj ha]

theorem memo_inj {a b : Memo FinMap} (h : memoNoun a = memoNoun b) : a = b := by
  refine toNoun_inj' (fun x y e => toNoun_inj' (fun u w e' => ?_) e) h
  obtain ⟨i1, d1⟩ := u
  obtain ⟨i2, d2⟩ := w
  simp only [entryNoun, Noun.cell.injEq] at e'
  rw [TKey.enc_inj i1 i2 e'.1, fdatum_inj e'.2]

end State
end Link
end Formalization
