import lemmas.RunS.RunMerge

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Tidy needs (track RN1, 2026-12-13; the flat need 2026-12-15)

Two facts about the shape of every lazy need that `$` of `+run` takes in a goal or hands back.  Both are facts
about the nouns alone: no premise on the state.

* `NormA` (of `RunLawA.lean`): no request of the need, sure or entry, holds a `%pair` of two `%none`s.
  `+cons-need` never makes one, and `+copy-need-make-ops` of two such pairs would drop a cell that both needs
  take apart.
* `KeysOK` (`RunLawA.lean`), (TAG) of design Q: no two entries of the need are at one block.  `+copy-lazy`
  indexes the entries of its second need by their blocks and loses an entry whose block is held twice.
* `Tidy`: both.

1. `keysOK_iff`, `normE_iff`, `tidy_ofSure`, `consNeed_none`, `noPNN_consNeed`.
2. `pairOK_of_noPNN`, `mergeOK_of_tidy`: **tidy needs can be merged without loss** (`MergeOK` of
   `RunMerge.lean`, the premise of the law of `+copy`).
3. `CopyR`, `copyNeed_rel`: the need that `+copy-need-make-ops` gives, as a relation on the three needs.
   `CopyR.norm`, `CopyR.laxIn`: it keeps `NoPNN` and (LAXIN).  `copyLazyL_tidy`: **`+copy-lazy` of tidy needs is
   tidy**, and keeps (LAXIN).
4. `Shape.noPNN`, `Shape.laxIn`: the copies that `+fork-need` makes.
5. `tidy_side`: the need of the fork that `+sect` makes of the needs of two branches (`+side`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {ans : CallAns}

/-! ## 1. Normal needs -/

/-- A tidy need: normal, and no two of its entries are at one block. -/
def Tidy (l : Lazy LS) : Prop := KeysOK l ∧ NormA l

theorem keysOK_iff {l : Lazy LS} : KeysOK l ↔ (l.ents.map (fun e => e.o)).Nodup := by
  unfold KeysOK entries
  rw [List.map_map]
  rfl

theorem normE_iff {l : Lazy LS} : NormE l ↔ ∀ e ∈ l.ents, NoPNN e.sure.ned := by
  constructor
  · intro h e he
    exact h ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)
  · intro h q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
    exact h e he

theorem tidy_ofSure {s : Sure LS} (hs : NoPNN s.ned) : Tidy (ofSure s) :=
  ⟨keysOK_ofSure s, hs, fun q hq => by cases hq⟩

theorem consNeed_none {a b : Need} (h : consNeed a b = Need.none) : a = Need.none ∧ b = Need.none := by
  unfold consNeed at h; split at h
  · assumption
  · cases h

theorem noPNN_consNeed {a b : Need} (ha : NoPNN a) (hb : NoPNN b) : NoPNN (consNeed a b) := by
  unfold consNeed; split
  · trivial
  · rename_i h; exact ⟨h, ha, hb⟩

/-! ## 2. Tidy needs can be merged -/

/-- A need without a pair of two `%none`s meets `PairOK` with every need. -/
theorem pairOK_of_noPNN : ∀ (l r : Need), NoPNN r → PairOK l r
  | Need.pair pl ql, Need.pair pr qr, h =>
    ⟨fun hh => h.1 ⟨hh.2.1, hh.2.2.2⟩, pairOK_of_noPNN pl pr h.2.1, pairOK_of_noPNN ql qr h.2.2⟩
  | Need.both _ hl tl, Need.both _ hr tr, h => ⟨pairOK_of_noPNN hl hr h.1, pairOK_of_noPNN tl tr h.2⟩
  | Need.both _ hl tl, Need.pair p q, h => ⟨pairOK_of_noPNN hl p h.2.1, pairOK_of_noPNN tl q h.2.2⟩
  | Need.pair pl ql, Need.both _ h t, hh => ⟨pairOK_of_noPNN pl h hh.1, pairOK_of_noPNN ql t hh.2⟩
  | Need.none, r, _ => by cases r <;> simp [PairOK]
  | Need.this _, r, _ => by cases r <;> simp [PairOK]
  | Need.lax _ _ _ _, r, _ => by cases r <;> simp [PairOK]
  | Need.pair _ _, Need.none, _ => by simp [PairOK]
  | Need.pair _ _, Need.this _, _ => by simp [PairOK]
  | Need.pair _ _, Need.lax _ _ _ _, _ => by simp [PairOK]
  | Need.both _ _ _, Need.none, _ => by simp [PairOK]
  | Need.both _ _ _, Need.this _, _ => by simp [PairOK]
  | Need.both _ _ _, Need.lax _ _ _ _, _ => by simp [PairOK]

theorem count_one_of_nodup {l : List Nat} (h : l.Nodup) {a : Nat} (ha : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 h
    rw [List.count_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [List.count_eq_zero.2 hb]; simp
    · rw [ih hl ha]
      have : b ≠ a := fun e => hb (e ▸ ha)
      simp [this]

/-- **Two needs that hold each block once can be merged without loss, when the second is normal** and their
`%lax` parts hold no pair. -/
theorem mergeOK_of_tidy {first second : Lazy LS} (K1 : KeysOK first) (K2 : KeysOK second) (N2 : NormA second)
    (X1 : laxOK first = true) (X2 : laxOK second = true) : MergeOK first second where
  pair := pairOK_of_noPNN _ _ N2.1
  laxl := X1
  laxr := X2
  once := fun e he m hm hem =>
    ⟨count_one_of_nodup (keysOK_iff.1 K1) (List.mem_map.2 ⟨e, he, rfl⟩),
      count_one_of_nodup (keysOK_iff.1 K2) (List.mem_map.2 ⟨m, hm, hem.symm⟩)⟩
  ents := fun e _ m hm _ => pairOK_of_noPNN _ _ (normE_iff.1 N2.2 m hm)

/-! ## 3. `+copy-lazy` of tidy needs -/

/-- **The need that `+copy-need-make-ops` gives**, as a relation on the two needs and the one: the cases of the
arm, with any register where the arm takes a new one. -/
inductive CopyR : Need → Need → Need → Prop
  | noneL (r : Need) : CopyR Need.none r r
  | noneR (l : Need) : CopyR l Need.none l
  | laxlax {gl rl gr rr : Nat} {hl tl hr tr a b : Need} : CopyR hl hr a → CopyR tl tr b →
      CopyR (Need.lax gl rl hl tl) (Need.lax gr rr hr tr) (Need.lax gl rl a b)
  | swap {l : Need} {gr rr : Nat} {hr tr n : Need} : CopyR (Need.lax gr rr hr tr) l n →
      CopyR l (Need.lax gr rr hr tr) n
  | laxthis (gl rl : Nat) (hl tl : Need) (x : Nat) : CopyR (Need.lax gl rl hl tl) (Need.this x) (Need.this x)
  | laxboth (gl rl : Nat) (hl tl : Need) (x : Nat) (h t : Need) :
      CopyR (Need.lax gl rl hl tl) (Need.both x h t) (Need.both x h t)
  | laxpair {gl rl : Nat} {hl tl p q a b : Need} : CopyR hl p a → CopyR tl q b →
      CopyR (Need.lax gl rl hl tl) (Need.pair p q) (Need.pair a b)
  | thisthis (rl rr : Nat) : CopyR (Need.this rl) (Need.this rr) (Need.this rl)
  | thisboth (rl x : Nat) (h t : Need) : CopyR (Need.this rl) (Need.both x h t) (Need.both x h t)
  | thispair (rl x : Nat) (p q : Need) : CopyR (Need.this rl) (Need.pair p q) (Need.both x p q)
  | boththis (x : Nat) (h t : Need) (rr : Nat) : CopyR (Need.both x h t) (Need.this rr) (Need.both x h t)
  | pairthis (p q : Need) (rr x : Nat) : CopyR (Need.pair p q) (Need.this rr) (Need.both x p q)
  | bothboth {rl x : Nat} {hl tl hr tr a b : Need} : CopyR hl hr a → CopyR tl tr b →
      CopyR (Need.both rl hl tl) (Need.both x hr tr) (Need.both x a b)
  | bothpair {rl x : Nat} {hl tl p q a b : Need} : CopyR hl p a → CopyR tl q b →
      CopyR (Need.both rl hl tl) (Need.pair p q) (Need.both x a b)
  | pairpair {pl ql pr qr a b : Need} : CopyR pl pr a → CopyR ql qr b →
      CopyR (Need.pair pl ql) (Need.pair pr qr) (consNeed a b)
  | pairboth {pl ql : Need} {x : Nat} {h t a b : Need} : CopyR pl h a → CopyR ql t b →
      CopyR (Need.pair pl ql) (Need.both x h t) (Need.both x a b)

theorem copyNeed_rel : ∀ (l r : Need) (ops : List Pole) (g g' : Gen TM) (n : Need) (ops' : List Pole),
    copyNeed l r ops g = some ((n, ops'), g') → CopyR l r n
  | Need.none, r, ops, g, g', n, ops', h => by
    have h' : some ((r, ops), g) = some ((n, ops'), g') := by
      rw [← h]; cases r <;> simp [copyNeed, pure, StateT.pure]
    cases h'; exact CopyR.noneL _
  | Need.this rl, Need.none, ops, g, g', n, ops', h => by
    rw [copyNeed_none] at h; cases h; exact CopyR.noneR _
  | Need.pair p q, Need.none, ops, g, g', n, ops', h => by
    rw [copyNeed_none] at h; cases h; exact CopyR.noneR _
  | Need.both x hd tl, Need.none, ops, g, g', n, ops', h => by
    rw [copyNeed_none] at h; cases h; exact CopyR.noneR _
  | Need.lax gl rl hl tl, Need.none, ops, g, g', n, ops', h => by
    rw [copyNeed_none] at h; cases h; exact CopyR.noneR _
  | Need.lax gl rl hl tl, Need.lax gr rr hr tr, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.lax gl rl a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact CopyR.laxlax (copyNeed_rel hl hr _ g g1 a ops1 h1) (copyNeed_rel tl tr _ g1 g' b _ h2)
  | Need.this x, Need.lax gr rr hr tr, ops, g, g', n, ops', h => by
    have e : copyNeed (Map := TM) (Need.this x) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.this x) ops := by simp only [copyNeed]
    rw [e] at h
    exact CopyR.swap (copyNeed_rel (Need.lax gr rr hr tr) (Need.this x) ops g g' n ops' h)
  | Need.both x hd tl, Need.lax gr rr hr tr, ops, g, g', n, ops', h => by
    have e : copyNeed (Map := TM) (Need.both x hd tl) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.both x hd tl) ops := by simp only [copyNeed]
    rw [e] at h
    exact CopyR.swap (copyNeed_rel (Need.lax gr rr hr tr) (Need.both x hd tl) ops g g' n ops' h)
  | Need.pair p q, Need.lax gr rr hr tr, ops, g, g', n, ops', h => by
    have e : copyNeed (Map := TM) (Need.pair p q) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.pair p q) ops := by simp only [copyNeed]
    rw [e] at h
    exact CopyR.swap (copyNeed_rel (Need.lax gr rr hr tr) (Need.pair p q) ops g g' n ops' h)
  | Need.lax gl rl hl tl, Need.this x, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    have h' : some ((Need.this x, laxWholeOps x gl rl hl tl ++ ops), g) = some ((n, ops'), g') := h
    cases h'; exact CopyR.laxthis _ _ _ _ _
  | Need.lax gl rl hl tl, Need.both x hd td, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd td, laxWholeOps x gl rl hl tl ++ ops), g) = some ((n, ops'), g') := h
    cases h'; exact CopyR.laxboth _ _ _ _ _ _ _
  | Need.lax gl rl hl tl, Need.pair p q, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.pair a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact CopyR.laxpair (copyNeed_rel hl p _ g g1 a ops1 h1) (copyNeed_rel tl q _ g1 g' b _ h2)
  | Need.this rl, Need.this rr, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    have h' : some ((Need.this rl, Pole.mov rl rr :: ops), g) = some ((n, ops'), g') := h
    cases h'; exact CopyR.thisthis _ _
  | Need.this rl, Need.both x hd tl, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd tl, Pole.mov x rl :: ops), g) = some ((n, ops'), g') := h
    cases h'; exact CopyR.thisboth _ _ _ _
  | Need.this rl, Need.pair p q, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    have h' : some ((Need.both g.re p q, Pole.mov g.re rl :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'; exact CopyR.thispair _ _ _ _
  | Need.both x hd tl, Need.this rr, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    have h' : some ((Need.both x hd tl, Pole.mov x rr :: ops), g) = some ((n, ops'), g') := h
    cases h'; exact CopyR.boththis _ _ _ _
  | Need.pair p q, Need.this rr, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    have h' : some ((Need.both g.re p q, Pole.mov g.re rr :: ops), ({ g with re := g.re + 1 } : Gen TM)) =
        some ((n, ops'), g') := h
    cases h'; exact CopyR.pairthis _ _ _ _
  | Need.both rl hl tl, Need.both x hr tr, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact CopyR.bothboth (copyNeed_rel hl hr _ g g1 a ops1 h1) (copyNeed_rel tl tr _ g1 g' b _ h2)
  | Need.both rl hl tl, Need.pair p q, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    obtain ⟨x, g0, h0, h⟩ := bindC_some h
    have e0 : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (x, g0) := h0
    cases e0
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed tl q y.2 >>= fun z => pure (Need.both g.re y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both g.re a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact CopyR.bothpair (copyNeed_rel hl p _ _ g1 a ops1 h1) (copyNeed_rel tl q _ g1 g' b _ h2)
  | Need.pair pl ql, Need.pair pr qr, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql qr y.2 >>= fun z => pure (consNeed y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((consNeed a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact CopyR.pairpair (copyNeed_rel pl pr _ g g1 a ops1 h1) (copyNeed_rel ql qr _ g1 g' b _ h2)
  | Need.pair pl ql, Need.both x hr tr, ops, g, g', n, ops', h => by
    simp only [copyNeed] at h
    obtain ⟨⟨a, ops1⟩, g1, h1, h⟩ := bindC_some (f := fun (y : Need × List Pole) =>
      (copyNeed ql tr y.2 >>= fun z => pure (Need.both x y.1 z.1, z.2) : CM TM (Need × List Pole))) h
    obtain ⟨⟨b, ops2⟩, g2, h2, h⟩ := bindC_some h
    have h' : some ((Need.both x a b, ops2), g2) = some ((n, ops'), g') := h
    cases h'
    exact CopyR.pairboth (copyNeed_rel pl hr _ g g1 a ops1 h1) (copyNeed_rel ql tr _ g1 g' b _ h2)
termination_by l r => (l.size + r.size, if r.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  all_goals simp [Need.size, Need.isLax]
  all_goals omega

/-- `+copy-need-make-ops` of two needs without a pair of two `%none`s makes none, and gives `%none` only for
two `%none`s. -/
theorem CopyR.norm {l r n : Need} (h : CopyR l r n) :
    NoPNN l → NoPNN r → NoPNN n ∧ (n = Need.none → l = Need.none ∧ r = Need.none) := by
  induction h with
  | noneL r => exact fun _ hr => ⟨hr, fun e => ⟨rfl, e⟩⟩
  | noneR l => exact fun hl _ => ⟨hl, fun e => ⟨e, rfl⟩⟩
  | laxlax _ _ iha ihb => exact fun hl hr => ⟨⟨(iha hl.1 hr.1).1, (ihb hl.2 hr.2).1⟩, fun e => by cases e⟩
  | swap _ ih => exact fun hl hr => ⟨(ih hr hl).1, fun e => ((ih hr hl).2 e).symm⟩
  | laxthis _ _ _ _ _ => exact fun _ _ => ⟨trivial, fun e => by cases e⟩
  | laxboth _ _ _ _ _ _ _ => exact fun _ hr => ⟨hr, fun e => by cases e⟩
  | laxpair _ _ iha ihb =>
    exact fun hl hr => ⟨⟨fun e => hr.1 ⟨((iha hl.1 hr.2.1).2 e.1).2, ((ihb hl.2 hr.2.2).2 e.2).2⟩,
      (iha hl.1 hr.2.1).1, (ihb hl.2 hr.2.2).1⟩, fun e => by cases e⟩
  | thisthis _ _ => exact fun _ _ => ⟨trivial, fun e => by cases e⟩
  | thisboth _ _ _ _ => exact fun _ hr => ⟨hr, fun e => by cases e⟩
  | thispair _ _ _ _ => exact fun _ hr => ⟨⟨hr.2.1, hr.2.2⟩, fun e => by cases e⟩
  | boththis _ _ _ _ => exact fun hl _ => ⟨hl, fun e => by cases e⟩
  | pairthis _ _ _ _ => exact fun hl _ => ⟨⟨hl.2.1, hl.2.2⟩, fun e => by cases e⟩
  | bothboth _ _ iha ihb => exact fun hl hr => ⟨⟨(iha hl.1 hr.1).1, (ihb hl.2 hr.2).1⟩, fun e => by cases e⟩
  | bothpair _ _ iha ihb =>
    exact fun hl hr => ⟨⟨(iha hl.1 hr.2.1).1, (ihb hl.2 hr.2.2).1⟩, fun e => by cases e⟩
  | pairpair _ _ iha ihb =>
    exact fun hl hr => ⟨noPNN_consNeed (iha hl.2.1 hr.2.1).1 (ihb hl.2.2 hr.2.2).1, fun e => by
      obtain ⟨ea, eb⟩ := consNeed_none e
      exact absurd ⟨((iha hl.2.1 hr.2.1).2 ea).1, ((ihb hl.2.2 hr.2.2).2 eb).1⟩ hl.1⟩
  | pairboth _ _ iha ihb =>
    exact fun hl hr => ⟨⟨(iha hl.2.1 hr.1).1, (ihb hl.2.2 hr.2).1⟩, fun e => by cases e⟩

/-- `+copy-need-make-ops` keeps (LAXIN): no pair comes into a `%lax` part. -/
theorem CopyR.laxIn {l r n : Need} (h : CopyR l r n) :
    ∀ i, laxIn i l = true → laxIn i r = true → laxIn i n = true := by
  induction h with
  | noneL r => exact fun _ _ hr => hr
  | noneR l => exact fun _ hl _ => hl
  | laxlax _ _ iha ihb =>
    intro i hl hr
    obtain ⟨a1, a2⟩ := laxIn_lax hl
    obtain ⟨b1, b2⟩ := laxIn_lax hr
    simp only [RunSpec.laxIn, Bool.and_eq_true]
    exact ⟨iha true a1 b1, ihb true a2 b2⟩
  | swap _ ih => exact fun i hl hr => ih i hr hl
  | laxthis _ _ _ _ _ => exact fun _ _ _ => rfl
  | laxboth _ _ _ _ _ _ _ => exact fun _ _ hr => hr
  | laxpair _ _ iha ihb =>
    intro i hl hr
    obtain ⟨a1, a2⟩ := laxIn_lax hl
    simp only [RunSpec.laxIn, Bool.and_eq_true] at hr ⊢
    exact ⟨⟨hr.1.1, iha false (laxIn_mono _ a1) hr.1.2⟩, ihb false (laxIn_mono _ a2) hr.2⟩
  | thisthis _ _ => exact fun _ _ _ => rfl
  | thisboth _ _ _ _ => exact fun _ _ hr => hr
  | thispair _ _ _ _ => exact fun _ _ hr => hr
  | boththis _ _ _ _ => exact fun _ hl _ => hl
  | pairthis _ _ _ _ => exact fun _ hl _ => hl
  | bothboth _ _ iha ihb =>
    intro i hl hr
    simp only [RunSpec.laxIn, Bool.and_eq_true] at hl hr ⊢
    exact ⟨⟨hl.1.1, iha false hl.1.2 hr.1.2⟩, ihb false hl.2 hr.2⟩
  | bothpair _ _ iha ihb =>
    intro i hl hr
    simp only [RunSpec.laxIn, Bool.and_eq_true] at hl hr ⊢
    exact ⟨⟨hl.1.1, iha false hl.1.2 hr.1.2⟩, ihb false hl.2 hr.2⟩
  | pairpair _ _ iha ihb =>
    intro i hl hr
    simp only [RunSpec.laxIn, Bool.and_eq_true] at hl hr
    unfold consNeed
    split
    · rfl
    · simp only [RunSpec.laxIn, Bool.and_eq_true]
      exact ⟨⟨hl.1.1, iha false hl.1.2 hr.1.2⟩, ihb false hl.2 hr.2⟩
  | pairboth _ _ iha ihb =>
    intro i hl hr
    simp only [RunSpec.laxIn, Bool.and_eq_true] at hl hr ⊢
    exact ⟨⟨hl.1.1, iha false hl.1.2 hr.1.2⟩, ihb false hl.2 hr.2⟩

/-- The `spin` of `+copy-lazy` over the entries of the first need: the blocks stay, in order, and every need is
normal and has its `%lax` parts without a pair. -/
theorem mergeEnts_tidy (idx : TM (LazyEnt LS)) : ∀ (f1 : List (LazyEnt LS)) (g g' : Gen TM) (out : List (LazyEnt LS)),
    mergeEnts idx f1 g = some (out, g') →
    (∀ e ∈ f1, NoPNN e.sure.ned ∧ laxIn false e.sure.ned = true) →
    (∀ k m, HoonMap.get idx k = some m → NoPNN m.sure.ned ∧ laxIn false m.sure.ned = true) →
    out.map (fun e => e.o) = f1.map (fun e => e.o) ∧ ∀ e ∈ out, NoPNN e.sure.ned ∧ laxIn false e.sure.ned = true
  | [], g, g', out, h, _, _ => by
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact ⟨rfl, fun e he => by cases he⟩
  | e :: rest, g, g', out, h, H1, H2 => by
    unfold mergeEnts at h
    obtain ⟨e', g1, he, h⟩ := bindC_some h
    obtain ⟨r, g2, hr, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    obtain ⟨hos, hT⟩ := mergeEnts_tidy idx rest g1 g2 r hr (fun e he => H1 e (List.mem_cons_of_mem _ he)) H2
    have key : e'.o = e.o ∧ NoPNN e'.sure.ned ∧ laxIn false e'.sure.ned = true := by
      unfold mergeEnt at he
      cases hi : HoonMap.get idx e.o with
      | none =>
        rw [hi] at he
        obtain ⟨rfl, rfl⟩ := pureC_some he
        exact ⟨rfl, H1 _ (by simp)⟩
      | some m =>
        rw [hi] at he
        by_cases hw : e.way ≠ m.way
        · simp only [if_pos hw] at he
          cases he
        · simp only [if_neg hw] at he
          obtain ⟨⟨ned, ops⟩, ga, hcn, he⟩ := bindC_some he
          obtain ⟨u, gb, hao, he⟩ := bindC_some he
          have he' : (entNe (S := LS) ⟨e.o, e.way, ⟨ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩).map
              (fun x => (x, gb)) = some (e', g1) := he
          unfold entNe at he'
          split at he'
          · cases he'
          · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he'
            obtain ⟨rfl, rfl⟩ := he'
            have R := copyNeed_rel _ _ _ _ _ _ _ hcn
            obtain ⟨a1, a2⟩ := H1 e (by simp)
            obtain ⟨b1, b2⟩ := H2 _ m hi
            exact ⟨rfl, (R.norm a1 b1).1, R.laxIn false a2 b2⟩
    refine ⟨by rw [List.map_cons, List.map_cons, hos, key.1], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact key.2
    · exact hT x hx

/-- **`+copy-lazy` of two tidy needs is tidy**, and keeps (LAXIN).  The entries of the result are those of the
first need, merged in place, then the entries of the second need at blocks that the first does not hold. -/
theorem copyLazyL_tidy (first second : Lazy LS) (o : Nat) (g g' : Gen TM) (out : Lazy LS)
    (h : copyLazyL o first second g = some (out, g')) (T1 : Tidy first) (T2 : Tidy second)
    (X1 : laxOK first = true) (X2 : laxOK second = true) : Tidy out ∧ laxOK out = true := by
  unfold copyLazyL at h
  obtain ⟨⟨n, K⟩, ga, hcn, h⟩ := bindC_some h
  obtain ⟨u, gb, hao, h⟩ := bindC_some h
  obtain ⟨hl1, hle1⟩ := laxOK_iff.1 X1
  obtain ⟨hl2, hle2⟩ := laxOK_iff.1 X2
  obtain ⟨K1, N1, E1⟩ := T1
  obtain ⟨K2, N2, E2⟩ := T2
  have R := copyNeed_rel _ _ _ _ _ _ _ hcn
  have hn : NoPNN n := (R.norm N1 N2).1
  have hx : laxIn false n = true := R.laxIn false hl1 hl2
  have fin : ∀ (es : List (LazyEnt LS)), (es.map (fun e => e.o)).Nodup →
      (∀ e ∈ es, NoPNN e.sure.ned ∧ laxIn false e.sure.ned = true) →
      Tidy (⟨⟨n, HoonSet.uni first.sure.lok second.sure.lok⟩, es⟩ : Lazy LS) ∧
        laxOK (⟨⟨n, HoonSet.uni first.sure.lok second.sure.lok⟩, es⟩ : Lazy LS) = true := fun es h1 h2 =>
    ⟨⟨keysOK_iff.2 h1, hn, normE_iff.2 (fun e he => (h2 e he).1)⟩, laxOK_iff.2 ⟨hx, fun e he => (h2 e he).2⟩⟩
  dsimp only at h
  by_cases h2 : second.ents.isEmpty = true
  · rw [if_pos h2] at h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact fin _ (keysOK_iff.1 K1) (fun e he => ⟨normE_iff.1 E1 e he, hle1 e he⟩)
  · rw [if_neg h2] at h
    by_cases h1 : first.ents.isEmpty = true
    · rw [if_pos h1] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact fin _ (keysOK_iff.1 K2) (fun e he => ⟨normE_iff.1 E2 e he, hle2 e he⟩)
    · rw [if_neg h1] at h
      by_cases ht : (!(tagsOnce (second.ents.map fun e => e.o))) = true
      · rw [if_pos ht] at h
        cases h
      · rw [if_neg ht] at h
        obtain ⟨merged, gc, hm, h⟩ := bindC_some h
        obtain ⟨rfl, rfl⟩ := pureC_some h
        obtain ⟨hos, hT⟩ := mergeEnts_tidy _ first.ents gb gc merged hm
          (fun e he => ⟨normE_iff.1 E1 e he, hle1 e he⟩)
          (fun k m hk => by
            obtain ⟨hm2, _⟩ := index_mem _ _ hk
            exact ⟨normE_iff.1 E2 m hm2, hle2 m hm2⟩)
        refine fin _ ?_ (fun e he => ?_)
        · rw [List.map_append, hos]
          refine List.nodup_append.2 ⟨keysOK_iff.1 K1,
            (keysOK_iff.1 K2).sublist (List.Sublist.map _ (List.filter_sublist)), ?_⟩
          intro a ha b hb hab
          obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hb
          have h3 := (List.mem_filter.1 hm').2
          rw [seen_eq] at h3
          have h4 : ¬ m.o ∈ first.ents.map (fun e : LazyEnt LS => e.o) := by
            intro hc
            rw [decide_eq_true hc] at h3
            cases h3
          exact h4 (hab ▸ ha)
        · rcases List.mem_append.1 he with h3 | h3
          · exact hT e h3
          · have h4 := (List.mem_filter.1 h3).1
            exact ⟨normE_iff.1 E2 e h4, hle2 e h4⟩

/-- `+copy` of tidy needs. -/
theorem copyL_tidy {first : NextL LS} {second : Lazy LS} {g g' : Gen TM} {nex : NextL LS}
    (h : copyL first second g = some (nex, g')) (T1 : Tidy first.laz) (T2 : Tidy second)
    (X1 : laxOK first.laz = true) (X2 : laxOK second = true) : Tidy nex.laz ∧ laxOK nex.laz = true := by
  unfold copyL at h
  obtain ⟨o, g1, _, h⟩ := bindC_some h
  obtain ⟨laz, g2, hl, h⟩ := bindC_some h
  obtain ⟨rfl, rfl⟩ := pureC_some h
  exact copyLazyL_tidy _ _ _ _ _ _ hl T1 T2 X1 X2

/-! ## 4. The copies of `+fork-need` -/

theorem Shape.none_iff {a b : Need} (h : Shape a b) : a = Need.none ↔ b = Need.none := by
  cases h <;> simp

/-- A need of the shape of a need without a pair of two `%none`s has none. -/
theorem Shape.noPNN {a b : Need} (h : Shape a b) : NoPNN b → NoPNN a := by
  induction h with
  | none => exact id
  | this _ _ => exact id
  | pair hp hq ihp ihq =>
    exact fun hb => ⟨fun hh => hb.1 ⟨hp.none_iff.1 hh.1, hq.none_iff.1 hh.2⟩, ihp hb.2.1, ihq hb.2.2⟩
  | both _ _ hh ht ihh iht => exact fun hb => ⟨ihh hb.1, iht hb.2⟩
  | lax _ _ _ _ hh ht ihh iht => exact fun hb => ⟨ihh hb.1, iht hb.2⟩

/-- A need of the shape of a need whose `%lax` parts hold no pair. -/
theorem Shape.laxIn {a b : Need} (h : Shape a b) : ∀ i, laxIn i b = true → laxIn i a = true := by
  induction h with
  | none => exact fun _ h => h
  | this _ _ => exact fun _ _ => rfl
  | pair _ _ ihp ihq =>
    intro i hb
    simp only [RunSpec.laxIn, Bool.and_eq_true] at hb ⊢
    exact ⟨⟨hb.1.1, ihp false hb.1.2⟩, ihq false hb.2⟩
  | both _ _ _ _ ihh iht =>
    intro i hb
    simp only [RunSpec.laxIn, Bool.and_eq_true] at hb ⊢
    exact ⟨⟨hb.1.1, ihh false hb.1.2⟩, iht false hb.2⟩
  | lax _ _ _ _ _ _ ihh iht =>
    intro i hb
    simp only [RunSpec.laxIn, Bool.and_eq_true] at hb ⊢
    exact ⟨ihh true hb.1, iht true hb.2⟩

/-! ## 5. The need of the fork that `+sect` makes -/

/-- An entry of a side: the sure need of the branch at its block, or an entry of the branch. -/
theorem mem_side {f : Nat} {y : Bool} {o : Nat} {laz : Lazy LS} {e : LazyEnt LS} (h : e ∈ side f y o laz) :
    (e.o = o ∧ e.sure = laz.sure) ∨ ∃ e0 ∈ laz.ents, e.o = e0.o ∧ e.sure = e0.sure := by
  unfold Lazy.side entIf at h
  rcases List.mem_append.1 h with h | h
  · split at h
    · cases h
    · rw [List.mem_singleton] at h
      subst h
      exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨e0, he0, rfl, rfl⟩

/-- The blocks of a side, in order: the block of the branch, where its sure need asks something, then the blocks
of its entries. -/
theorem side_os (f : Nat) (y : Bool) (o : Nat) (laz : Lazy LS) :
    ((side f y o laz).map (fun e => e.o)).Sublist (o :: laz.ents.map (fun e => e.o)) := by
  unfold Lazy.side entIf
  rw [List.map_append, List.map_map]
  split
  · exact List.Sublist.cons _ (List.Sublist.refl _)
  · exact List.Sublist.refl _

/-- **The need of the fork that `+sect` makes of the needs of two branches is tidy** when they are and the
blocks of the branches and of their entries are all different; it keeps (LAXIN). -/
theorem tidy_side {l0 l1 : Lazy LS} (f yes nuh : Nat) (T0 : Tidy l0) (T1 : Tidy l1) (X0 : laxOK l0 = true)
    (X1 : laxOK l1 = true)
    (hnd : ((yes :: l0.ents.map (fun e => e.o)) ++ (nuh :: l1.ents.map (fun e => e.o))).Nodup) :
    Tidy (⟨Sure.bunt, side f true yes l0 ++ side f false nuh l1⟩ : Lazy LS) ∧
      laxOK (⟨Sure.bunt, side f true yes l0 ++ side f false nuh l1⟩ : Lazy LS) = true := by
  obtain ⟨a1, a2⟩ := laxOK_iff.1 X0
  obtain ⟨b1, b2⟩ := laxOK_iff.1 X1
  have hall : ∀ e ∈ side f true yes l0 ++ side f false nuh l1, NoPNN e.sure.ned ∧ laxIn false e.sure.ned = true := by
    intro e he
    rcases List.mem_append.1 he with h | h
    · rcases mem_side h with ⟨_, hs⟩ | ⟨e0, he0, _, hs⟩
      · rw [hs]; exact ⟨T0.2.1, a1⟩
      · rw [hs]; exact ⟨normE_iff.1 T0.2.2 e0 he0, a2 e0 he0⟩
    · rcases mem_side h with ⟨_, hs⟩ | ⟨e0, he0, _, hs⟩
      · rw [hs]; exact ⟨T1.2.1, b1⟩
      · rw [hs]; exact ⟨normE_iff.1 T1.2.2 e0 he0, b2 e0 he0⟩
  refine ⟨⟨keysOK_iff.2 ?_, trivial, normE_iff.2 (fun e he => (hall e he).1)⟩,
    laxOK_iff.2 ⟨rfl, fun e he => (hall e he).2⟩⟩
  show ((side f true yes l0 ++ side f false nuh l1).map (fun e => e.o)).Nodup
  rw [List.map_append]
  exact hnd.sublist ((side_os f true yes l0).append (side_os f false nuh l1))

/-! ## 6. The `%both` half of the normal form (`NoBNN`, `NormB`; since 2026-12-23, run 44) -/

theorem normB_ofSure {s : Sure LS} (hs : NoBNN s.ned) : NormB (ofSure s) :=
  ⟨hs, fun e he => by cases he⟩

theorem noBNN_consNeed {a b : Need} (ha : NoBNN a) (hb : NoBNN b) : NoBNN (consNeed a b) := by
  unfold consNeed; split
  · trivial
  · exact ⟨ha, hb⟩

/-- `+copy-need-make-ops` of two normal needs makes no `%both` of two `%none`s. -/
theorem CopyR.normB {l r n : Need} (h : CopyR l r n) :
    NoPNN l → NoPNN r → NoBNN l → NoBNN r → NoBNN n := by
  induction h with
  | noneL r => exact fun _ _ _ hr => hr
  | noneR l => exact fun _ _ hl _ => hl
  | laxlax _ _ iha ihb => exact fun pl pr hl hr => ⟨iha pl.1 pr.1 hl.1 hr.1, ihb pl.2 pr.2 hl.2 hr.2⟩
  | swap _ ih => exact fun pl pr hl hr => ih pr pl hr hl
  | laxthis _ _ _ _ _ => exact fun _ _ _ _ => trivial
  | laxboth _ _ _ _ _ _ _ => exact fun _ _ _ hr => hr
  | laxpair _ _ iha ihb =>
    exact fun pl pr hl hr => ⟨iha pl.1 pr.2.1 hl.1 hr.1, ihb pl.2 pr.2.2 hl.2 hr.2⟩
  | thisthis _ _ => exact fun _ _ _ _ => trivial
  | thisboth _ _ _ _ => exact fun _ _ _ hr => hr
  | thispair _ _ _ _ => exact fun _ pr _ hr => ⟨pr.1, hr.1, hr.2⟩
  | boththis _ _ _ _ => exact fun _ _ hl _ => hl
  | pairthis _ _ _ _ => exact fun pl _ hl _ => ⟨pl.1, hl.1, hl.2⟩
  | bothboth h1 h2 iha ihb =>
    exact fun pl pr hl hr => ⟨fun e => hl.1 ⟨((h1.norm pl.1 pr.1).2 e.1).1, ((h2.norm pl.2 pr.2).2 e.2).1⟩,
      iha pl.1 pr.1 hl.2.1 hr.2.1, ihb pl.2 pr.2 hl.2.2 hr.2.2⟩
  | bothpair h1 h2 iha ihb =>
    exact fun pl pr hl hr => ⟨fun e => hl.1 ⟨((h1.norm pl.1 pr.2.1).2 e.1).1, ((h2.norm pl.2 pr.2.2).2 e.2).1⟩,
      iha pl.1 pr.2.1 hl.2.1 hr.1, ihb pl.2 pr.2.2 hl.2.2 hr.2⟩
  | pairpair _ _ iha ihb =>
    exact fun pl pr hl hr => noBNN_consNeed (iha pl.2.1 pr.2.1 hl.1 hr.1) (ihb pl.2.2 pr.2.2 hl.2 hr.2)
  | pairboth h1 h2 iha ihb =>
    exact fun pl pr hl hr => ⟨fun e => hr.1 ⟨((h1.norm pl.2.1 pr.1).2 e.1).2, ((h2.norm pl.2.2 pr.2).2 e.2).2⟩,
      iha pl.2.1 pr.1 hl.1 hr.2.1, ihb pl.2.2 pr.2 hl.2 hr.2.2⟩

/-- The `spin` of `+copy-lazy` over the entries of the first need keeps the `%both` half of the normal form. -/
theorem mergeEnts_normB (idx : TM (LazyEnt LS)) : ∀ (f1 : List (LazyEnt LS)) (g g' : Gen TM) (out : List (LazyEnt LS)),
    mergeEnts idx f1 g = some (out, g') →
    (∀ e ∈ f1, NoPNN e.sure.ned ∧ NoBNN e.sure.ned) →
    (∀ k m, HoonMap.get idx k = some m → NoPNN m.sure.ned ∧ NoBNN m.sure.ned) →
    ∀ e ∈ out, NoBNN e.sure.ned
  | [], g, g', out, h, _, _ => by
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact fun e he => by cases he
  | e :: rest, g, g', out, h, H1, H2 => by
    unfold mergeEnts at h
    obtain ⟨e', g1, he, h⟩ := bindC_some h
    obtain ⟨r, g2, hr, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    have hT := mergeEnts_normB idx rest g1 g2 r hr (fun e he => H1 e (List.mem_cons_of_mem _ he)) H2
    have key : NoBNN e'.sure.ned := by
      unfold mergeEnt at he
      cases hi : HoonMap.get idx e.o with
      | none =>
        rw [hi] at he
        obtain ⟨rfl, rfl⟩ := pureC_some he
        exact (H1 _ (by simp)).2
      | some m =>
        rw [hi] at he
        by_cases hw : e.way ≠ m.way
        · simp only [if_pos hw] at he
          cases he
        · simp only [if_neg hw] at he
          obtain ⟨⟨ned, ops⟩, ga, hcn, he⟩ := bindC_some he
          obtain ⟨u, gb, hao, he⟩ := bindC_some he
          have he' : (entNe (S := LS) ⟨e.o, e.way, ⟨ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩).map
              (fun x => (x, gb)) = some (e', g1) := he
          unfold entNe at he'
          split at he'
          · cases he'
          · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he'
            obtain ⟨rfl, rfl⟩ := he'
            have R := copyNeed_rel _ _ _ _ _ _ _ hcn
            obtain ⟨a1, a2⟩ := H1 e (by simp)
            obtain ⟨b1, b2⟩ := H2 _ m hi
            exact R.normB a1 b1 a2 b2
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact key
    · exact hT x hx

/-- **`+copy-lazy` of two normal needs keeps the `%both` half of the normal form.** -/
theorem copyLazyL_normB (first second : Lazy LS) (o : Nat) (g g' : Gen TM) (out : Lazy LS)
    (h : copyLazyL o first second g = some (out, g')) (N1 : NormA first) (N2 : NormA second)
    (B1 : NormB first) (B2 : NormB second) : NormB out := by
  unfold copyLazyL at h
  obtain ⟨⟨n, K⟩, ga, hcn, h⟩ := bindC_some h
  obtain ⟨u, gb, hao, h⟩ := bindC_some h
  obtain ⟨N1, E1⟩ := N1
  obtain ⟨N2, E2⟩ := N2
  have R := copyNeed_rel _ _ _ _ _ _ _ hcn
  have hn : NoBNN n := R.normB N1 N2 B1.1 B2.1
  dsimp only at h
  by_cases h2 : second.ents.isEmpty = true
  · rw [if_pos h2] at h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact ⟨hn, B1.2⟩
  · rw [if_neg h2] at h
    by_cases h1 : first.ents.isEmpty = true
    · rw [if_pos h1] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact ⟨hn, B2.2⟩
    · rw [if_neg h1] at h
      by_cases ht : (!(tagsOnce (second.ents.map fun e => e.o))) = true
      · rw [if_pos ht] at h
        cases h
      · rw [if_neg ht] at h
        obtain ⟨merged, gc, hm, h⟩ := bindC_some h
        obtain ⟨rfl, rfl⟩ := pureC_some h
        have hT := mergeEnts_normB _ first.ents gb gc merged hm
          (fun e he => ⟨normE_iff.1 E1 e he, B1.2 e he⟩)
          (fun k m hk => by
            obtain ⟨hm2, _⟩ := index_mem _ _ hk
            exact ⟨normE_iff.1 E2 m hm2, B2.2 m hm2⟩)
        refine ⟨hn, fun e he => ?_⟩
        rcases List.mem_append.1 he with h3 | h3
        · exact hT e h3
        · exact B2.2 e (List.mem_filter.1 h3).1

/-- `+copy` of normal needs. -/
theorem copyL_normB {first : NextL LS} {second : Lazy LS} {g g' : Gen TM} {nex : NextL LS}
    (h : copyL first second g = some (nex, g')) (N1 : NormA first.laz) (N2 : NormA second)
    (B1 : NormB first.laz) (B2 : NormB second) : NormB nex.laz := by
  unfold copyL at h
  obtain ⟨o, g1, _, h⟩ := bindC_some h
  obtain ⟨laz, g2, hl, h⟩ := bindC_some h
  obtain ⟨rfl, rfl⟩ := pureC_some h
  exact copyLazyL_normB _ _ _ _ _ _ hl N1 N2 B1 B2

/-- A need of the shape of a need without a `%both` of two `%none`s has none. -/
theorem Shape.noBNN {a b : Need} (h : Shape a b) : NoBNN b → NoBNN a := by
  induction h with
  | none => exact id
  | this _ _ => exact id
  | pair _ _ ihp ihq => exact fun hb => ⟨ihp hb.1, ihq hb.2⟩
  | both _ _ hh ht ihh iht =>
    exact fun hb => ⟨fun e => hb.1 ⟨hh.none_iff.1 e.1, ht.none_iff.1 e.2⟩, ihh hb.2.1, iht hb.2.2⟩
  | lax _ _ _ _ _ _ ihh iht => exact fun hb => ⟨ihh hb.1, iht hb.2⟩

/-- The need of the fork that `+sect` makes of the needs of two branches keeps the `%both` half. -/
theorem normB_side {l0 l1 : Lazy LS} (f yes nuh : Nat) (B0 : NormB l0) (B1 : NormB l1) :
    NormB (⟨Sure.bunt, side f true yes l0 ++ side f false nuh l1⟩ : Lazy LS) := by
  refine ⟨trivial, fun e he => ?_⟩
  rcases List.mem_append.1 he with h | h
  · rcases mem_side h with ⟨_, hs⟩ | ⟨e0, he0, _, hs⟩
    · rw [hs]; exact B0.1
    · rw [hs]; exact B0.2 e0 he0
  · rcases mem_side h with ⟨_, hs⟩ | ⟨e0, he0, _, hs⟩
    · rw [hs]; exact B1.1
    · rw [hs]; exact B1.2 e0 he0

end Formalization.SkaModel.RunSpec
