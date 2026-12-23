import lemmas.RunS.RunSoftRun
import lemmas.RunS.RunHintStep
import lemmas.RunS.RunHintCore

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The entry of a block whose need `+split-need` takes apart (track RN1, 2026-12-16) (Fable)

`+split-need` (Hoon line 6452) takes a need about a cell apart into a need about its head and a need about its
tail, and puts ops in front of the block: a `con` where the need has a register for the whole cell, and the ops of
`+lax-whole` and `+lax-parts` where it has a `%lax` part.  This file proves that the block entered with the two
halves about `x` and `y` does what the block before did, entered with the need about `[x y]`.

1. `MustL`, `SplitL`: `+must-at` (line 6491) and `+split-need` as relations, with the `%lax` cases that `MustN`
   and `SplitN` of the soft gates leave out.
2. `splitForm`: the form of the whole need that the forms of the halves and the ops leave.
3. `MustL.sem`, `SplitL.sem`: the halves filled and the ops run, against the need filled, on one store.
4. `split_entry`: the entry of the block (`EntryRel`), with the looks (`splitLok_looks`) and other requests.
5. `mustAt_specL`, `splitNeed_specL`: the model's arms give the relations, and ops in front of the block.
6. `split_step`: one `+split-sure` as an equation of `RunS`, the shape of `tri_step`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. `+must-at` and `+split-need` as relations -/

/-- `+must-at` (Hoon line 6491): the need `h` gives the register `hr` of the whole noun, the need `nh` that fills
it, and ops.  A `%both` and a `%this` have the register.  A pair and a `%none` get a new one.  A `%lax` gets a new
one and the ops of `+lax-whole`: it is met with the noun whole. -/
inductive MustL (N : Nat) : Need → Nat → Need → List Pole → Prop
  | both (r : Nat) (h t : Need) : MustL N (Need.both r h t) r (Need.both r h t) []
  | this (r : Nat) : MustL N (Need.this r) r (Need.this r) []
  | pair (p q : Need) (w : Nat) (hw : N ≤ w) : MustL N (Need.pair p q) w (Need.both w p q) []
  | none (w : Nat) (hw : N ≤ w) : MustL N Need.none w (Need.this w) []
  | lax (g r : Nat) (h t : Need) (w : Nat) (hw : N ≤ w) :
      MustL N (Need.lax g r h t) w (Need.this w) (laxWholeOps w g r h t)

/-- `+split-need` (Hoon line 6452): the need, its halves, and the ops in the order they stand in front of the
block.  A `%lax` need is met in parts: its halves are its parts, the ops are those of `+lax-parts`. -/
inductive SplitL (N : Nat) : Need → Need → Need → List Pole → Prop
  | pair (p q : Need) : SplitL N (Need.pair p q) p q []
  | none : SplitL N Need.none Need.none Need.none []
  | this (r h t : Nat) (hh : N ≤ h) (ht : N ≤ t) (hne : h ≠ t) :
      SplitL N (Need.this r) (Need.this h) (Need.this t) [Pole.con h t r]
  | both (r : Nat) {h t nh nt : Need} {hr tr : Nat} {Kh Kt : List Pole} (mh : MustL N h hr nh Kh)
      (mt : MustL N t tr nt Kt) (hne : hr ≠ tr) :
      SplitL N (Need.both r h t) nh nt (Pole.con hr tr r :: (Kt ++ Kh))
  | lax (g r : Nat) (h t : Need) : SplitL N (Need.lax g r h t) h t (laxPartsOps g r)

theorem MustL.mono {N N' : Nat} {h nh : Need} {hr : Nat} {K : List Pole} (M : MustL N h hr nh K) (hle : N' ≤ N) :
    MustL N' h hr nh K := by
  cases M with
  | both _ h t => exact MustL.both _ h t
  | this _ => exact MustL.this _
  | pair p q _ hw => exact MustL.pair p q _ (Nat.le_trans hle hw)
  | none _ hw => exact MustL.none _ (Nat.le_trans hle hw)
  | lax g r h t _ hw => exact MustL.lax g r h t _ (Nat.le_trans hle hw)

/-- The register of `+must-at` is one of the need or new; the ops and the new need name it and registers of the
need; the new need fits the nouns that the need fits. -/
theorem MustL.facts {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh) :
    (hr ∈ flattenNeed h ∨ N ≤ hr) ∧ (∀ p ∈ Kh, ∀ z ∈ Opt.poleRegs p, z = hr ∨ z ∈ flattenNeed h) ∧
    (∀ z ∈ flattenNeed nh, z = hr ∨ z ∈ flattenNeed h) ∧ (∀ x, fits nh x = fits h x) := by
  cases M with
  | both _ h t =>
    exact ⟨Or.inl (by simp [flattenNeed]), fun _ hp => (by cases hp), fun z hz => Or.inr hz, fun _ => rfl⟩
  | this _ =>
    exact ⟨Or.inl (by simp [flattenNeed]), fun _ hp => (by cases hp), fun z hz => Or.inr hz, fun _ => rfl⟩
  | pair p q _ hw =>
    refine ⟨Or.inr hw, fun _ hp => (by cases hp), fun z hz => ?_, fun x => by cases x <;> rfl⟩
    simp only [flattenNeed, List.mem_cons] at hz ⊢
    exact hz
  | none _ hw =>
    refine ⟨Or.inr hw, fun _ hp => (by cases hp), fun z hz => ?_, fun x => by rw [fits_this, fits_none]⟩
    simp only [flattenNeed, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact Or.inl hz
  | lax g r h t _ hw =>
    refine ⟨Or.inr hw, regs_laxWhole hr g r h t, fun z hz => ?_, fun x => by rw [fits_this, fits_lax]⟩
    simp only [flattenNeed, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact Or.inl hz

/-! ## 2. The form of the whole need -/

/-- The form of a half of a `%both`: a `%lax` half is met whole (`+must-at`), with 0 in its parts. -/
def halfForm (f : Form) : Need → Form
  | Need.lax _ _ _ _ => whole
  | _ => f

/-- The form `f1` on the registers of `L`, `f2` on the others. -/
def pickF (L : List Nat) (f1 f2 : Form) : Form :=
  ⟨fun z => if z ∈ L then f1.isWhole z else f2.isWhole z, fun z => if z ∈ L then f1.rest z else f2.rest z⟩

theorem pickF_in (L : List Nat) (f1 f2 : Form) {z : Nat} (h : z ∈ L) :
    (pickF L f1 f2).isWhole z = f1.isWhole z ∧ (pickF L f1 f2).rest z = f1.rest z := by
  simp [pickF, h]

theorem pickF_out (L : List Nat) (f1 f2 : Form) {z : Nat} (h : z ∉ L) :
    (pickF L f1 f2).isWhole z = f2.isWhole z ∧ (pickF L f1 f2).rest z = f2.rest z := by
  simp [pickF, h]

/-- **The form of the need that is split**, from the forms `fh`, `ft` of its halves: `fh` on the registers of the
head, `ft` on those of the tail; a `%lax` half of a `%both` whole; a `%lax` need in parts, with 0 in its register
of the whole. -/
def splitForm (fh ft : Form) : Need → Form
  | Need.pair p _ => pickF (flattenNeed p) fh ft
  | Need.both _ h t => pickF (flattenNeed h) (halfForm fh h) (halfForm ft t)
  | Need.lax g r h _ =>
    ⟨fun z => if z = g then false else (pickF (flattenNeed h) fh ft).isWhole z,
      fun z => if z = r then A 0 else (pickF (flattenNeed h) fh ft).rest z⟩
  | _ => fh

/-! ## 3. The halves and the ops against the need, on one store -/

theorem fillNeed_none_of {f : Form} {n : Need} {v : Noun} {m : Regs} (h : fits n v = false) :
    fillNeed f n v m = none := by
  have := fillNeed_isSome f n v m
  rw [h] at this
  cases e : fillNeed f n v m with
  | none => rfl
  | some a => rw [e] at this; cases this

theorem fillNeed_some_of (f : Form) {n : Need} {v : Noun} (m : Regs) (h : fits n v = true) :
    ∃ a, fillNeed f n v m = some a := by
  have := fillNeed_isSome f n v m
  rw [h] at this
  cases e : fillNeed f n v m with
  | none => rw [e] at this; cases this
  | some a => exact ⟨a, rfl⟩

theorem fits_of_fill {f : Form} {n : Need} {v : Noun} {m a : Regs} (h : fillNeed f n v m = some a) :
    fits n v = true := by
  have := fillNeed_isSome f n v m
  rw [h] at this
  exact this.symm

theorem fits_false_of_fill {f : Form} {n : Need} {v : Noun} {m : Regs} (h : fillNeed f n v m = none) :
    fits n v = false := by
  have := fillNeed_isSome f n v m
  rw [h] at this
  exact this.symm

/-- A `%both` filled has the whole noun in its register. -/
theorem get_both (f : Form) (r : Nat) (p q : Need) (hr : r ∉ flattenNeed p ++ flattenNeed q) (x : Noun)
    (m a : Regs) (e : fillNeed f (Need.both r p q) x m = some a) : HoonMap.get a r = some (some x) := by
  cases x with
  | atom k => simp [fillNeed] at e
  | cell u v =>
    simp only [fillNeed] at e
    cases e1 : fillNeed f p u (HoonMap.put m r (some (Noun.cell u v))) with
    | none => rw [e1] at e; simp at e
    | some m1 =>
      rw [e1] at e
      have g2 := fillNeed_get f q v m1 a e r (fun h => hr (List.mem_append_right _ h))
      have g1 := fillNeed_get f p u _ m1 e1 r (fun h => hr (List.mem_append_left _ h))
      rw [g2, g1, HoonMap.get_put, if_pos rfl]

/-- A register of `+must-at` that is not new holds the noun once the need is filled. -/
theorem MustL.old {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hnd : (flattenNeed h).Nodup) (hlt : hr < N) (F : Form) (x : Noun) (m b : Regs)
    (e : fillNeed F h x m = some b) : HoonMap.get b hr = some (some x) := by
  cases M with
  | both _ h t =>
    simp only [flattenNeed] at hnd
    exact get_both F hr h t (List.nodup_cons.1 hnd).1 x m b e
  | this _ =>
    rw [fillNeed_this] at e
    cases e
    rw [HoonMap.get_put, if_pos rfl]
  | pair p q _ hw => omega
  | none _ hw => omega
  | lax g r h t _ hw => omega

/-- The put of the noun in the register of `+must-at` changes nothing below `N`, on a store that holds what the
filled need holds there. -/
theorem MustL.agreeP {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hnd : (flattenNeed h).Nodup) (F : Form) (x : Noun) (m b : Regs) (e : fillNeed F h x m = some b) (b' : Regs)
    (hb : HoonMap.get b' hr = HoonMap.get b hr) : Agree N b' (HoonMap.put b' hr (some x)) := by
  by_cases hN : N ≤ hr
  · exact (Agree.refl N b').put_right hr _ hN
  · rw [put_same b' hr (some x) (hb.trans (M.old hnd (by omega) F x m b e))]
    exact Agree.refl _ _

/-- The new need of `+must-at` filled has the noun in the register. -/
theorem MustL.read {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hnd : (flattenNeed h).Nodup) (hlt : ∀ z ∈ flattenNeed h, z < N) (f : Form) (x : Noun) (m a : Regs)
    (e : fillNeed f nh x m = some a) : read hr a = some x := by
  cases M with
  | both _ h t =>
    simp only [flattenNeed] at hnd
    exact read_of_get (get_both f hr h t (List.nodup_cons.1 hnd).1 x m a e)
  | this _ =>
    rw [fillNeed_this] at e
    cases e
    exact read_put _ _ _
  | pair p q _ hw =>
    refine read_of_get (get_both f hr p q (fun hw' => ?_) x m a e)
    have := hlt hr (by simp only [flattenNeed]; exact hw')
    omega
  | none _ hw =>
    rw [fillNeed_this] at e
    cases e
    exact read_put _ _ _
  | lax g r h t _ hw =>
    rw [fillNeed_this] at e
    cases e
    exact read_put _ _ _

/-- **`+must-at` on one store**: the new need filled and the ops run is the need filled, in the form of the half
(a `%lax` whole), and the noun put in the register. -/
theorem MustL.sem {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hnd : (flattenNeed h).Nodup) (hlt : ∀ z ∈ flattenNeed h, z < N) (f : Form) (x : Noun) (m : Regs) :
    (fillNeed f nh x m).bind (lopS Kh) =
      (fillNeed (halfForm f h) h x m).map (HoonMap.put · hr (some x)) := by
  cases M with
  | both _ p q =>
    show (fillNeed f (Need.both hr p q) x m).bind (lopS []) =
      (fillNeed f (Need.both hr p q) x m).map (HoonMap.put · hr (some x))
    rw [bind_lopS_nil]
    simp only [flattenNeed] at hnd
    cases e : fillNeed f (Need.both hr p q) x m with
    | none => rfl
    | some b =>
      show some b = some (HoonMap.put b hr (some x))
      rw [put_same b hr (some x) (get_both f hr p q (List.nodup_cons.1 hnd).1 x m b e)]
  | this _ =>
    show (fillNeed f (Need.this hr) x m).bind (lopS []) =
      (fillNeed f (Need.this hr) x m).map (HoonMap.put · hr (some x))
    rw [bind_lopS_nil, fillNeed_this]
    show some (HoonMap.put m hr (some x)) = some (HoonMap.put (HoonMap.put m hr (some x)) hr (some x))
    rw [put_same (HoonMap.put m hr (some x)) hr (some x) (by rw [HoonMap.get_put, if_pos rfl])]
  | pair p q _ hw =>
    show (fillNeed f (Need.both hr p q) x m).bind (lopS []) =
      (fillNeed f (Need.pair p q) x m).map (HoonMap.put · hr (some x))
    rw [bind_lopS_nil]
    have hwp : hr ∉ flattenNeed p := fun hw' => by
      have := hlt hr (by simp only [flattenNeed]; exact List.mem_append_left _ hw'); omega
    have hwq : hr ∉ flattenNeed q := fun hw' => by
      have := hlt hr (by simp only [flattenNeed]; exact List.mem_append_right _ hw'); omega
    cases x with
    | atom k => rfl
    | cell u v =>
      show (fillNeed f p u (HoonMap.put m hr (some (Noun.cell u v)))).bind (fillNeed f q v) =
        ((fillNeed f p u m).bind (fillNeed f q v)).map (HoonMap.put · hr (some (Noun.cell u v)))
      rw [fillNeed_put f hr _ p u m hwp]
      cases e : fillNeed f p u m with
      | none => rfl
      | some m1 => exact fillNeed_put f hr _ q v m1 hwq
  | none _ hw =>
    show (fillNeed f (Need.this hr) x m).bind (lopS []) = (fillNeed f Need.none x m).map (HoonMap.put · hr (some x))
    rw [bind_lopS_nil, fillNeed_this, fillNeed_none]
    rfl
  | lax g r h t _ hw =>
    show (fillNeed f (Need.this hr) x m).bind (lopS (laxWholeOps hr g r h t)) =
      (fillNeed whole (Need.lax g r h t) x m).map (HoonMap.put · hr (some x))
    have hw' : hr ∉ flattenNeed (Need.lax g r h t) := fun hw' => by have := hlt hr hw'; omega
    have hgr : g ≠ r := by
      simp only [flattenNeed] at hnd
      intro e
      exact (List.nodup_cons.1 hnd).1 (by rw [e]; exact List.mem_cons_self ..)
    rw [fillNeed_this, ← fillNeed_put whole hr (some x) (Need.lax g r h t) x m hw',
      fillNeed_lax_whole whole g r h t x _ rfl]
    show lopS (laxWholeOps hr g r h t) (HoonMap.put m hr (some x)) = _
    rw [lopS_laxWhole hr g r h t _ x (read_put m hr x) hgr]
    rfl

/-- The halves of `+split-need` name registers of the need or new ones. -/
theorem SplitL.regs {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K) :
    ∀ z ∈ flattenNeed nh ++ flattenNeed nt, z ∈ flattenNeed ned ∨ N ≤ z := by
  intro z hz
  cases S with
  | pair _ _ => exact Or.inl (by simp only [flattenNeed]; exact hz)
  | none => simp [flattenNeed] at hz
  | this r h t hh ht hne =>
    simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inr hh
    · exact Or.inr ht
  | both r mh mt hne =>
    obtain ⟨hh1, _, hh3, _⟩ := mh.facts
    obtain ⟨ht1, _, ht3, _⟩ := mt.facts
    simp only [flattenNeed, List.mem_cons, List.mem_append]
    rcases List.mem_append.1 hz with hz | hz
    · rcases hh3 z hz with rfl | h'
      · rcases hh1 with h' | h'
        · exact Or.inl (Or.inr (Or.inl h'))
        · exact Or.inr h'
      · exact Or.inl (Or.inr (Or.inl h'))
    · rcases ht3 z hz with rfl | h'
      · rcases ht1 with h' | h'
        · exact Or.inl (Or.inr (Or.inr h'))
        · exact Or.inr h'
      · exact Or.inl (Or.inr (Or.inr h'))
  | lax g r _ _ =>
    refine Or.inl ?_
    simp only [flattenNeed, List.mem_cons]
    exact Or.inr (Or.inr hz)

set_option maxHeartbeats 1600000 in
/-- **`+split-need` on one store.**  The need about `[x y]`, in the form `splitForm fh ft`, against the halves
about `x` and `y` in the forms `fh` and `ft` and then the ops: where the need cannot be filled the halves cannot;
where it can, the halves can, the ops end with `[%0 ~]`, and the store agrees below `N` with the store of the
need. -/
theorem SplitL.sem {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K)
    (hnd : (flattenNeed ned).Nodup) (hlt : ∀ z ∈ flattenNeed ned, z < N) (hlax : laxIn false ned = true)
    (fh ft : Form) (x y : Noun) (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs) :
    (fillNeed (splitForm fh ft ned) ned (Noun.cell x y) m = Option.none →
      (fillNeed fh nh x m).bind (fillNeed ft nt y) = Option.none) ∧
    ∀ m2, fillNeed (splitForm fh ft ned) ned (Noun.cell x y) m = some m2 →
      ∃ m2' m3', (fillNeed fh nh x m).bind (fillNeed ft nt y) = some m2' ∧
        runOps O scry st m2' tr K = some (Tone.zero (A 0), m3', tr, st) ∧ Agree N m2 m3' := by
  cases S with
  | pair _ _ =>
    simp only [flattenNeed] at hnd
    obtain ⟨_, _, n3⟩ := List.nodup_append.1 hnd
    have hF : fillNeed (splitForm fh ft (Need.pair nh nt)) (Need.pair nh nt) (Noun.cell x y) m =
        (fillNeed fh nh x m).bind (fillNeed ft nt y) := by
      show (fillNeed (pickF (flattenNeed nh) fh ft) nh x m).bind (fillNeed (pickF (flattenNeed nh) fh ft) nt y) = _
      rw [fillNeed_congr (pickF (flattenNeed nh) fh ft) fh nh x m (fun z hz => pickF_in _ _ _ hz)]
      congr 1; funext m1
      exact fillNeed_congr (pickF (flattenNeed nh) fh ft) ft nt y m1
        (fun z hz => pickF_out _ _ _ (fun hz' => n3 z hz' z hz rfl))
    rw [hF]
    exact ⟨fun e => e, fun m2 e => ⟨m2, m2, e, rfl, Agree.refl _ _⟩⟩
  | none =>
    refine ⟨(fun e => by rw [fillNeed_none] at e; cases e), fun m2 e => ?_⟩
    rw [fillNeed_none] at e
    cases e
    refine ⟨m, m, ?_, rfl, Agree.refl _ _⟩
    rw [fillNeed_none]
    exact fillNeed_none ft y m
  | this r h t hh ht hne =>
    refine ⟨(fun e => by rw [fillNeed_this] at e; cases e), fun m2 e => ?_⟩
    rw [fillNeed_this] at e
    cases e
    refine ⟨HoonMap.put (HoonMap.put m h (some x)) t (some y), _, ?_,
      runOps_con O scry st tr h t r _ x y ?_ (read_put _ _ _), ?_⟩
    · rw [fillNeed_this]
      exact fillNeed_this ft t y _
    · rw [read_put_ne _ h t _ hne]
      exact read_put _ _ _
    · exact (((Agree.refl N m).put_right h _ hh).put_right t _ ht).put r _
  | lax g r _ _ =>
    simp only [flattenNeed] at hnd
    obtain ⟨hg, hnd1⟩ := List.nodup_cons.1 hnd
    obtain ⟨hr, hnd2⟩ := List.nodup_cons.1 hnd1
    obtain ⟨_, _, n3⟩ := List.nodup_append.1 hnd2
    have hgr : g ≠ r := fun e => hg (by rw [e]; exact List.mem_cons_self ..)
    have hgi : g ∉ flattenNeed nh ++ flattenNeed nt := fun e => hg (List.mem_cons_of_mem _ e)
    have hl : laxIn true nh = true ∧ laxIn true nt = true := by
      have : (laxIn true nh && laxIn true nt) = true := hlax
      simpa using this
    have fx := fits_inner nh x hl.1
    have fy := fits_inner nt y hl.2
    generalize hFd : splitForm fh ft (Need.lax g r nh nt) = F
    have hFg : F.isWhole g = false := by
      rw [← hFd]
      show (if g = g then false else _) = false
      rw [if_pos rfl]
    have hFr : F.rest r = A 0 := by
      rw [← hFd]
      show (if r = r then A 0 else _) = A 0
      rw [if_pos rfl]
    have hFi : ∀ z, z ∈ flattenNeed nh ++ flattenNeed nt →
        F.isWhole z = (pickF (flattenNeed nh) fh ft).isWhole z ∧ F.rest z = (pickF (flattenNeed nh) fh ft).rest z := by
      intro z hz
      rw [← hFd]
      have hzg : z ≠ g := fun e => hgi (e ▸ hz)
      have hzr : z ≠ r := fun e => hr (e ▸ hz)
      constructor
      · show (if z = g then false else _) = _
        rw [if_neg hzg]
      · show (if z = r then A 0 else _) = _
        rw [if_neg hzr]
    have hFh : ∀ z ∈ flattenNeed nh, F.isWhole z = fh.isWhole z ∧ F.rest z = fh.rest z := fun z hz => by
      obtain ⟨a, b⟩ := hFi z (List.mem_append_left _ hz)
      obtain ⟨c, d⟩ := pickF_in (flattenNeed nh) fh ft hz
      exact ⟨a.trans c, b.trans d⟩
    have hFt : ∀ z ∈ flattenNeed nt, F.isWhole z = ft.isWhole z ∧ F.rest z = ft.rest z := fun z hz => by
      obtain ⟨a, b⟩ := hFi z (List.mem_append_right _ hz)
      obtain ⟨c, d⟩ := pickF_out (flattenNeed nh) fh ft (fun hz' => n3 z hz' z hz rfl)
      exact ⟨a.trans c, b.trans d⟩
    have hF : fillNeed F (Need.lax g r nh nt) (Noun.cell x y) m =
        ((fillNeed fh nh x m).bind (fillNeed ft nt y)).map
          (fun a => HoonMap.put (HoonMap.put a g (some (A 1))) r (some (A 0))) := by
      rw [fillNeed_lax_cell, if_neg (fun hc => hc.elim (fun h1 => by rw [hFg] at h1; cases h1)
        (fun h2 => h2 ⟨fx, fy⟩)), hFr, fillNeed_congr F fh nh x _ hFh,
        fillNeed_put fh r _ nh x _ (fun e => hr (List.mem_append_left _ e)),
        fillNeed_put fh g _ nh x m (fun e => hgi (List.mem_append_left _ e))]
      cases e1 : fillNeed fh nh x m with
      | none => rfl
      | some m1 =>
        show fillNeed F nt y (HoonMap.put (HoonMap.put m1 g (some (A 1))) r (some (A 0))) =
          (fillNeed ft nt y m1).map _
        rw [fillNeed_congr F ft nt y _ hFt, fillNeed_put ft r _ nt y _ (fun e => hr (List.mem_append_right _ e)),
          fillNeed_put ft g _ nt y m1 (fun e => hgi (List.mem_append_right _ e))]
        cases fillNeed ft nt y m1 <;> rfl
    rw [hF]
    cases e2 : (fillNeed fh nh x m).bind (fillNeed ft nt y) with
    | none => exact ⟨fun _ => rfl, fun m2 e => by cases e⟩
    | some c =>
      refine ⟨fun e => (by cases e), fun m2 e => ?_⟩
      have e' : some (HoonMap.put (HoonMap.put c g (some (A 1))) r (some (A 0))) = some m2 := e
      cases e'
      exact ⟨c, _, rfl, runOps_lopS O scry st tr (laxPartsOps g r) c _ rfl, Agree.refl _ _⟩
  | @both r h t nh nt hr tl Kh Kt mh mt hne =>
    simp only [flattenNeed] at hnd
    obtain ⟨hrn, hnd1⟩ := List.nodup_cons.1 hnd
    obtain ⟨hndh, hndt, n3⟩ := List.nodup_append.1 hnd1
    have hrN : r < N := hlt r (by simp [flattenNeed])
    have hlth : ∀ z ∈ flattenNeed h, z < N := fun z hz =>
      hlt z (by simp only [flattenNeed]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hz))
    have hltt : ∀ z ∈ flattenNeed t, z < N := fun z hz =>
      hlt z (by simp only [flattenNeed]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hz))
    have hrh : r ∉ flattenNeed h := fun e => hrn (List.mem_append_left _ e)
    have hrt : r ∉ flattenNeed t := fun e => hrn (List.mem_append_right _ e)
    obtain ⟨hh1, hh2, hh3, hh4⟩ := mh.facts
    obtain ⟨ht1, ht2, ht3, ht4⟩ := mt.facts
    have hhrt : hr ∉ flattenNeed t := fun e => by
      rcases hh1 with h' | h'
      · exact n3 hr h' hr e rfl
      · have := hltt hr e; omega
    have htrh : tl ∉ flattenNeed h := fun e => by
      rcases ht1 with h' | h'
      · exact n3 tl e tl h' rfl
      · have := hlth tl e; omega
    have hrhr : r ≠ hr := fun e => by
      rcases hh1 with h' | h'
      · exact hrh (e ▸ h')
      · omega
    have hrtr : r ≠ tl := fun e => by
      rcases ht1 with h' | h'
      · exact hrt (e ▸ h')
      · omega
    have hhrnt : hr ∉ flattenNeed nt := fun e => (ht3 hr e).elim hne hhrt
    generalize hc : Noun.cell x y = c
    generalize hFh : halfForm fh h = Fh
    generalize hFt : halfForm ft t = Ft
    have hF : fillNeed (splitForm fh ft (Need.both r h t)) (Need.both r h t) c m =
        ((fillNeed Fh h x m).bind (fillNeed Ft t y)).map (HoonMap.put · r (some c)) := by
      subst hc hFh hFt
      show (fillNeed (pickF (flattenNeed h) (halfForm fh h) (halfForm ft t)) h x
          (HoonMap.put m r (some (Noun.cell x y)))).bind
        (fillNeed (pickF (flattenNeed h) (halfForm fh h) (halfForm ft t)) t y) = _
      rw [fillNeed_congr _ (halfForm fh h) h x _ (fun z hz => pickF_in _ _ _ hz),
        fillNeed_put (halfForm fh h) r _ h x m hrh]
      cases e1 : fillNeed (halfForm fh h) h x m with
      | none => rfl
      | some b1 =>
        show fillNeed _ t y (HoonMap.put b1 r _) = (fillNeed (halfForm ft t) t y b1).map _
        rw [fillNeed_congr _ (halfForm ft t) t y _
          (fun z hz => pickF_out _ _ _ (fun hz' => n3 z hz' z hz rfl)),
          fillNeed_put (halfForm ft t) r _ t y b1 hrt]
    rw [hF]
    refine ⟨fun e => ?_, fun m2 e => ?_⟩
    · cases e1 : fillNeed fh nh x m with
      | none => rfl
      | some m1 =>
        show fillNeed ft nt y m1 = Option.none
        have fx : fits h x = true := by rw [← hh4]; exact fits_of_fill e1
        obtain ⟨b1, eb1⟩ := fillNeed_some_of Fh m fx
        rw [eb1] at e
        have e' : (fillNeed Ft t y b1).map (HoonMap.put · r (some c)) = Option.none := e
        have e3 : fillNeed Ft t y b1 = Option.none := by
          cases e3 : fillNeed Ft t y b1 with
          | none => rfl
          | some d => rw [e3] at e'; cases e'
        exact fillNeed_none_of (by rw [ht4]; exact fits_false_of_fill e3)
    · cases eb1 : fillNeed Fh h x m with
      | none => rw [eb1] at e; cases e
      | some b1 =>
        rw [eb1] at e
        have e' : (fillNeed Ft t y b1).map (HoonMap.put · r (some c)) = some m2 := e
        cases eb2 : fillNeed Ft t y b1 with
        | none => rw [eb2] at e'; cases e'
        | some b2 =>
          rw [eb2] at e'
          have em2 : HoonMap.put b2 r (some c) = m2 := Option.some.inj e'
          subst em2
          have fx := fits_of_fill eb1
          have fy := fits_of_fill eb2
          obtain ⟨m1, e1⟩ := fillNeed_some_of fh m (show fits nh x = true by rw [hh4]; exact fx)
          obtain ⟨m2', e2⟩ := fillNeed_some_of ft m1 (show fits nt y = true by rw [ht4]; exact fy)
          have MH := mh.sem hndh hlth fh x m
          rw [e1, hFh, eb1] at MH
          have MH' : lopS Kh m1 = some (HoonMap.put b1 hr (some x)) := MH
          have MT := mt.sem hndt hltt ft y m1
          obtain ⟨d, ed⟩ := fillNeed_some_of Ft m1 fy
          rw [e2, hFt, ed] at MT
          have MT' : lopS Kt m2' = some (HoonMap.put d tl (some y)) := MT
          have cm := fillNeed_comm Ft (lopS Kh) t y m1 (fun z hz u a => lopS_put z u Kh a (fun p hp hzp => by
            rcases hh2 p hp z hzp with rfl | h'
            · exact hhrt hz
            · exact n3 z h' z hz rfl))
          rw [ed, MH'] at cm
          have cm' : lopS Kh d = fillNeed Ft t y (HoonMap.put b1 hr (some x)) := cm
          rw [fillNeed_put Ft hr _ t y b1 hhrt, eb2] at cm'
          have cm2 : lopS Kh d = some (HoonMap.put b2 hr (some x)) := cm'
          have k2 : lopS Kh (HoonMap.put d tl (some y)) =
              some (HoonMap.put (HoonMap.put b2 hr (some x)) tl (some y)) := by
            rw [lopS_put tl _ Kh d (fun p hp hzp => by
              rcases hh2 p hp tl hzp with h' | h'
              · exact hne h'.symm
              · exact htrh h'), cm2]
            rfl
          have k3 : lopS (Kt ++ Kh) (HoonMap.put m2' r (some c)) =
              some (HoonMap.put (HoonMap.put (HoonMap.put b2 hr (some x)) tl (some y)) r (some c)) := by
            rw [lopS_put r _ (Kt ++ Kh) m2' (fun p hp hzp => by
              rcases List.mem_append.1 hp with hp | hp
              · rcases ht2 p hp r hzp with h' | h'
                · exact hrtr h'
                · exact hrt h'
              · rcases hh2 p hp r hzp with h' | h'
                · exact hrhr h'
                · exact hrh h'), lopS_append, MT']
            show (lopS Kh (HoonMap.put d tl (some y))).map _ = _
            rw [k2]
            rfl
          have rh : read hr m2' = some x := by
            rw [read_congr (fillNeed_get ft nt y m1 m2' e2 hr hhrnt)]
            exact mh.read hndh hlth fh x m m1 e1
          have rt : read tl m2' = some y := mt.read hndt hltt ft y m1 m2' e2
          refine ⟨m2', HoonMap.put (HoonMap.put (HoonMap.put b2 hr (some x)) tl (some y)) r (some c),
            by rw [e1]; exact e2, ?_, ?_⟩
          · show runOps O scry st m2' tr ([Pole.con hr tl r] ++ (Kt ++ Kh)) = _
            rw [runOps_append, runOps_con O scry st tr hr tl r m2' x y rh rt, ← hc]
            exact runOps_lopS O scry st tr _ _ _ (by rw [hc]; exact k3)
          · refine Agree.put ?_ r _
            have a1 : Agree N b2 (HoonMap.put b2 hr (some x)) :=
              mh.agreeP hndh Fh x m b1 eb1 b2 (fillNeed_get Ft t y b1 b2 eb2 hr hhrt)
            have a2 : Agree N (HoonMap.put b2 hr (some x)) (HoonMap.put (HoonMap.put b2 hr (some x)) tl (some y)) :=
              mt.agreeP hndt Ft y b1 b2 eb2 _ (by rw [HoonMap.get_put, if_neg (fun e => hne e.symm)])
            exact a1.trans a2


/-- The ops of `+split-need` name registers of the need or new ones. -/
theorem SplitL.kregs {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K) :
    ∀ p ∈ K, ∀ z ∈ Opt.poleRegs p, z ∈ flattenNeed ned ∨ N ≤ z := by
  intro p hp z hz
  cases S with
  | pair _ _ => cases hp
  | none => cases hp
  | this r h t hh ht hne =>
    rw [List.mem_singleton.1 hp] at hz
    simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inr hh
    · exact Or.inr ht
    · exact Or.inl (by simp [flattenNeed])
  | @both r h t _ _ hr tl Kh Kt mh mt hne =>
    obtain ⟨hh1, hh2, _, _⟩ := mh.facts
    obtain ⟨ht1, ht2, _, _⟩ := mt.facts
    have eh : ∀ z, z = hr ∨ z ∈ flattenNeed h → z ∈ flattenNeed (Need.both r h t) ∨ N ≤ z := fun z hz => by
      simp only [flattenNeed, List.mem_cons, List.mem_append]
      rcases hz with rfl | h'
      · rcases hh1 with h' | h'
        · exact Or.inl (Or.inr (Or.inl h'))
        · exact Or.inr h'
      · exact Or.inl (Or.inr (Or.inl h'))
    have et : ∀ z, z = tl ∨ z ∈ flattenNeed t → z ∈ flattenNeed (Need.both r h t) ∨ N ≤ z := fun z hz => by
      simp only [flattenNeed, List.mem_cons, List.mem_append]
      rcases hz with rfl | h'
      · rcases ht1 with h' | h'
        · exact Or.inl (Or.inr (Or.inr h'))
        · exact Or.inr h'
      · exact Or.inl (Or.inr (Or.inr h'))
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact eh _ (Or.inl rfl)
      · exact et _ (Or.inl rfl)
      · exact Or.inl (by simp [flattenNeed])
    · rcases List.mem_append.1 hp with hp | hp
      · exact et z (ht2 p hp z hz)
      · exact eh z (hh2 p hp z hz)
  | lax g r _ _ =>
    simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have hz' : z = g := by simpa [Opt.poleRegs] using hz
      exact Or.inl (by rw [hz']; simp [flattenNeed])
    · have hz' : z = r := by simpa [Opt.poleRegs] using hz
      exact Or.inl (by rw [hz']; simp [flattenNeed])

/-! ## 4. The entry of the block -/

/-- `EntryRel` with no property of the store, from the two cases as implications. -/
theorem entryRel_intro {N : Nat} (O : Oracle σ) (scry : Noun) (K : List Pole) (st : σ) (tr : Trace)
    (x : Option Regs) (m' : Regs) (rqs' : List Req)
    (hn : x = Option.none → fills m' rqs' = Option.none)
    (hs : ∀ m2, x = some m2 → ∃ m2' m3', fills m' rqs' = some m2' ∧
      runOps O scry st m2' tr K = some (Tone.zero (A 0), m3', tr, st) ∧ Agree N m2 m3') :
    EntryRel O scry N (fun _ => True) K st tr x m' rqs' := by
  unfold EntryRel
  cases x with
  | none => exact Or.inl (hn rfl)
  | some m2 =>
    obtain ⟨a, b, c, d, e⟩ := hs m2 rfl
    exact ⟨a, b, c, d, e, trivial⟩

set_option maxHeartbeats 800000 in
/-- **The entry of a block whose need is split.**  Before: the request of the need about `[x y]`, in the form
`splitForm fh ft`.  After: the requests of the halves about `x` and `y`, in the forms `fh` and `ft`, and the ops
of `+split-need` in front of the body.  The looks of the need are those of the halves (`+split-sure`).  The other
requests `RS` of the block name other registers. -/
theorem split_entry {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K)
    (hnd : (flattenNeed ned).Nodup) (hlt : ∀ z ∈ flattenNeed ned, z < N) (hlax : laxIn false ned = true)
    {lok lh lt : LS} (hl : splitLok lok = some (lh, lt)) (x y : Noun) (o : Nat) (fh ft : Form) (RS : List Req)
    (hap : ∀ q ∈ RS, ∀ z ∈ flattenNeed q.sur.ned, z < N ∧ z ∉ flattenNeed ned)
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (a a' : Regs) (hA : Agree N a a') :
    EntryRel O scry N (fun _ => True) K st tr
      (fills a (⟨o, ⟨ned, lok⟩, Noun.cell x y, splitForm fh ft ned⟩ :: RS)) a'
      (⟨o, ⟨nh, lh⟩, x, fh⟩ :: ⟨o, ⟨nt, lt⟩, y, ft⟩ :: RS) := by
  have sem := fun b => S.sem hnd hlt hlax fh ft x y O scry st tr b
  generalize hF : splitForm fh ft ned = F at sem ⊢
  have e1 : fills a (⟨o, ⟨ned, lok⟩, Noun.cell x y, F⟩ :: RS) =
      (fills a RS).bind (fillReq · ⟨o, ⟨ned, lok⟩, Noun.cell x y, F⟩) := by
    have := fills_swap [⟨o, ⟨ned, lok⟩, Noun.cell x y, F⟩] RS a (fun q hq e he z hz hz' => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      subst hq
      exact (hap e he z hz').2 hz)
    rw [List.singleton_append] at this
    rw [this, fills_append]
    congr 1; funext b; exact fills_one b _
  have e2 : fills a' (⟨o, ⟨nh, lh⟩, x, fh⟩ :: ⟨o, ⟨nt, lt⟩, y, ft⟩ :: RS) =
      (fills a' RS).bind (fills · [⟨o, ⟨nh, lh⟩, x, fh⟩, ⟨o, ⟨nt, lt⟩, y, ft⟩]) := by
    rw [← fills_append]
    exact fills_swap [⟨o, ⟨nh, lh⟩, x, fh⟩, ⟨o, ⟨nt, lt⟩, y, ft⟩] RS a' (fun q hq e he z hz hz' => by
      have h1 := hap e he z hz'
      have h2 : z ∈ flattenNeed nh ++ flattenNeed nt := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact List.mem_append_left _ hz
        · exact List.mem_append_right _ hz
      rcases S.regs z h2 with h3 | h3
      · exact h1.2 h3
      · omega)
  -- the block's own requests, on two stores that agree below `N`
  have core : ∀ b b', Agree N b b' →
      (fillReq b ⟨o, ⟨ned, lok⟩, Noun.cell x y, F⟩ = Option.none →
        fills b' [⟨o, ⟨nh, lh⟩, x, fh⟩, ⟨o, ⟨nt, lt⟩, y, ft⟩] = Option.none) ∧
      ∀ m2, fillReq b ⟨o, ⟨ned, lok⟩, Noun.cell x y, F⟩ = some m2 →
        ∃ m2' m3', fills b' [⟨o, ⟨nh, lh⟩, x, fh⟩, ⟨o, ⟨nt, lt⟩, y, ft⟩] = some m2' ∧
          runOps O scry st m2' tr K = some (Tone.zero (A 0), m3', tr, st) ∧ Agree N m2 m3' := by
    intro b b' hAb
    have hq : fillReq b ⟨o, ⟨ned, lok⟩, Noun.cell x y, F⟩ =
        if ((HoonSet.toList lh).all (fun a => (slot? a x).isSome) &&
          (HoonSet.toList lt).all (fun a => (slot? a y).isSome)) then fillNeed F ned (Noun.cell x y) b
        else Option.none := by
      show (if (HoonSet.toList lok).all (fun a => (slot? a (Noun.cell x y)).isSome) then _ else _) = _
      rw [splitLok_looks hl x y]
    have hc : fills b' [⟨o, ⟨nh, lh⟩, x, fh⟩, ⟨o, ⟨nt, lt⟩, y, ft⟩] =
        (if (HoonSet.toList lh).all (fun a => (slot? a x).isSome) then fillNeed fh nh x b' else Option.none).bind
          (fun z => if (HoonSet.toList lt).all (fun a => (slot? a y).isSome) then fillNeed ft nt y z
            else Option.none) := by
      rw [fills_cons]
      show (fillReq b' ⟨o, ⟨nh, lh⟩, x, fh⟩).bind (fun z => fills z [⟨o, ⟨nt, lt⟩, y, ft⟩]) =
        (fillReq b' ⟨o, ⟨nh, lh⟩, x, fh⟩).bind (fun z => fillReq z ⟨o, ⟨nt, lt⟩, y, ft⟩)
      congr 1; funext z; exact fills_one z _
    rw [hq, hc]
    cases c1 : (HoonSet.toList lh).all (fun a => (slot? a x).isSome) with
    | false => exact ⟨fun _ => rfl, fun m2 e => by simp at e⟩
    | true =>
      cases c2 : (HoonSet.toList lt).all (fun a => (slot? a y).isSome) with
      | false =>
        refine ⟨fun _ => ?_, fun m2 e => by simp at e⟩
        show (fillNeed fh nh x b').bind (fun _ => Option.none) = Option.none
        cases fillNeed fh nh x b' <;> rfl
      | true =>
        show (fillNeed F ned (Noun.cell x y) b = Option.none →
            (fillNeed fh nh x b').bind (fillNeed ft nt y) = Option.none) ∧
          ∀ m2, fillNeed F ned (Noun.cell x y) b = some m2 →
            ∃ m2' m3', (fillNeed fh nh x b').bind (fillNeed ft nt y) = some m2' ∧
              runOps O scry st m2' tr K = some (Tone.zero (A 0), m3', tr, st) ∧ Agree N m2 m3'
        obtain ⟨s1, s2⟩ := sem b'
        have hfr := FRel.fillNeed F ned (Noun.cell x y) hAb
        refine ⟨fun e => ?_, fun m2 e => ?_⟩
        · rw [e] at hfr
          exact s1 (FRel.none_left hfr)
        · rw [e] at hfr
          obtain ⟨mb, emb, hAm⟩ := FRel.some_left hfr
          obtain ⟨m2', m3', f1, f2, f3⟩ := s2 mb emb
          exact ⟨m2', m3', f1, f2, hAm.trans f3⟩
  have hR := FRel.fills RS hA
  refine entryRel_intro O scry K st tr _ _ _ (fun e => ?_) (fun m2 e => ?_)
  · rw [e1] at e
    rw [e2]
    cases eb : fills a RS with
    | none =>
      rw [eb] at hR
      rw [FRel.none_left hR]
      rfl
    | some b =>
      rw [eb] at hR e
      obtain ⟨b', eb', hAb⟩ := FRel.some_left hR
      rw [eb']
      exact (core b b' hAb).1 e
  · rw [e1] at e
    rw [e2]
    cases eb : fills a RS with
    | none => rw [eb] at e; cases e
    | some b =>
      rw [eb] at hR e
      obtain ⟨b', eb', hAb⟩ := FRel.some_left hR
      rw [eb']
      exact (core b b' hAb).2 m2 e

/-! ## 5. The model's arms give the relations -/

theorem Prep.drop {K : Nat → List Pole} {g g' : Gen TM} (h : Prep K g g') : g'.drop = g.drop := by
  have e := congrArg (fun g : Gen TM => g.drop) h.rest
  exact e

/-- The new need of `+must-at` names no register twice. -/
theorem MustL.nodup {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hnd : (flattenNeed h).Nodup) (hlt : ∀ z ∈ flattenNeed h, z < N) : (flattenNeed nh).Nodup := by
  cases M with
  | both _ h t => exact hnd
  | this _ => exact hnd
  | pair p q _ hw =>
    simp only [flattenNeed] at hnd hlt ⊢
    exact List.nodup_cons.2 ⟨fun h' => by have := hlt hr h'; omega, hnd⟩
  | none _ hw => simp [flattenNeed]
  | lax g r h t _ hw => simp [flattenNeed]

/-- **`+must-at`** (Hoon line 6491) in a state that emits code: `MustL`, with the ops in front of the body of
the block `o`, and a register below the new counter. -/
theorem mustAt_specL {h nh : Need} {hr o : Nat} {g g' : Gen TM} (e : mustAt o h g = some ((hr, nh), g'))
    (hd : g.drop = false) (hreg : ∀ r ∈ flattenNeed h, r < g.re) :
    ∃ K, MustL g.re h hr nh K ∧ Prep (fun x => if x = o then K else []) g g' ∧ hr < g'.re := by
  have pnil : Prep (fun x => if x = o then ([] : List Pole) else []) g g :=
    (Prep.refl g).congr (fun y => by split <;> rfl)
  have pre1 : Prep (fun x => if x = o then ([] : List Pole) else []) g ({ g with re := g.re + 1 } : Gen TM) :=
    (Prep.re g _ (Nat.le_succ _)).congr (fun y => by split <;> rfl)
  cases h with
  | both r h1 t1 =>
    have e' : some ((r, Need.both r h1 t1), g) = some ((hr, nh), g') := e
    cases e'
    exact ⟨[], MustL.both _ _ _, pnil, hreg _ (by simp [flattenNeed])⟩
  | this r =>
    have e' : some ((r, Need.this r), g) = some ((hr, nh), g') := e
    cases e'
    exact ⟨[], MustL.this _, pnil, hreg _ (by simp [flattenNeed])⟩
  | pair p q =>
    have e' : some ((g.re, Need.both g.re p q), ({ g with re := g.re + 1 } : Gen TM)) = some ((hr, nh), g') := e
    cases e'
    exact ⟨[], MustL.pair _ _ _ (Nat.le_refl _), pre1, Nat.lt_succ_self _⟩
  | none =>
    have e' : some ((g.re, Need.this g.re), ({ g with re := g.re + 1 } : Gen TM)) = some ((hr, nh), g') := e
    cases e'
    exact ⟨[], MustL.none _ (Nat.le_refl _), pre1, Nat.lt_succ_self _⟩
  | lax g0 r h1 t1 =>
    obtain ⟨w, g1, e1, e⟩ := bindC_some e
    have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (w, g1) := e1
    cases e1'
    obtain ⟨u, g3, e3, e⟩ := bindC_some e
    have e' : some ((g.re, Need.this g.re), g3) = some ((hr, nh), g') := e
    cases e'
    have hr3 : g'.re = g.re + 1 := addOps_re e3
    have P2 := prep_addOps ({ g with re := g.re + 1 } : Gen TM) g' o (laxWholeOps g.re g0 r h1 t1) hd e3
    exact ⟨_, MustL.lax g0 r h1 t1 g.re (Nat.le_refl _),
      ((Prep.re g _ (Nat.le_succ _)).trans P2).congr (fun y => by by_cases hy : y = o <;> simp [hy]), by omega⟩

set_option maxHeartbeats 1600000 in
/-- **`+split-need`** (Hoon line 6452) in a state that emits code, for any need: `SplitL`, the ops in front of
the body of the block `o`, and halves that name no register twice, each below the new counter. -/
theorem splitNeed_specL {ned nh nt : Need} {o : Nat} {g g' : Gen TM}
    (h : splitNeed ned o g = some ((nh, nt), g')) (hd : g.drop = false)
    (hnd : (flattenNeed ned).Nodup) (hreg : ∀ r ∈ flattenNeed ned, r < g.re) :
    ∃ K, SplitL g.re ned nh nt K ∧ Prep (fun x => if x = o then K else []) g g' ∧
      (flattenNeed nh ++ flattenNeed nt).Nodup ∧ (∀ z ∈ flattenNeed nh ++ flattenNeed nt, z < g'.re) ∧
      (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < g'.re) := by
  have pnil : Prep (fun x => if x = o then ([] : List Pole) else []) g g :=
    (Prep.refl g).congr (fun y => by split <;> rfl)
  cases ned with
  | pair p q =>
    have h' : some ((p, q), g) = some ((nh, nt), g') := h
    cases h'
    simp only [flattenNeed] at hnd hreg
    exact ⟨[], SplitL.pair _ _, pnil, hnd, hreg, fun _ hp => (by cases hp)⟩
  | none =>
    have h' : some ((Need.none, Need.none), g) = some ((nh, nt), g') := h
    cases h'
    exact ⟨[], SplitL.none, pnil, List.nodup_nil, fun r hr => (by cases hr), fun _ hp => (by cases hp)⟩
  | lax g0 r h1 t1 =>
    obtain ⟨u, g3, e3, h⟩ := bindC_some h
    have h' : some ((h1, t1), g3) = some ((nh, nt), g') := h
    cases h'
    have hr3 : g'.re = g.re := addOps_re e3
    have P2 := prep_addOps g g' o (laxPartsOps g0 r) hd e3
    simp only [flattenNeed] at hnd hreg
    refine ⟨_, SplitL.lax g0 r _ _, P2, (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2, fun z hz => ?_,
      fun p hp x hx => ?_⟩
    · rw [hr3]
      exact hreg z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    · simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hr3]
      rcases hp with rfl | rfl
      · have hx' : x = g0 := by simpa [Opt.poleRegs] using hx
        rw [hx']
        exact hreg _ (List.mem_cons_self ..)
      · have hx' : x = r := by simpa [Opt.poleRegs] using hx
        rw [hx']
        exact hreg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | this r =>
    obtain ⟨h1, g1, e1, h⟩ := bindC_some h
    have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (h1, g1) := e1
    cases e1'
    obtain ⟨t1, g2, e2, h⟩ := bindC_some h
    have e2' : some (g.re + 1, ({ g with re := g.re + 1 + 1 } : Gen TM)) = some (t1, g2) := e2
    cases e2'
    obtain ⟨u, g3, e3, h⟩ := bindC_some h
    have h' : some ((Need.this g.re, Need.this (g.re + 1)), g3) = some ((nh, nt), g') := h
    cases h'
    have hr3 : g'.re = g.re + 1 + 1 := addOps_re e3
    have hrN : r < g.re := hreg r (by simp [flattenNeed])
    have P1 : Prep (fun _ => []) g ({ g with re := g.re + 1 + 1 } : Gen TM) := Prep.re g _ (by omega)
    have P2 := prep_addOps ({ g with re := g.re + 1 + 1 } : Gen TM) g' o [Pole.con g.re (g.re + 1) r] hd e3
    refine ⟨[Pole.con g.re (g.re + 1) r], SplitL.this r _ _ (Nat.le_refl _) (by omega) (by omega),
      (P1.trans P2).congr (fun y => by by_cases hy : y = o <;> simp [hy]), by simp [flattenNeed], fun x hx => ?_,
      fun p hp x hx => ?_⟩
    · simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · rw [List.mem_singleton.1 hp] at hx
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  | both r h0 t0 =>
    obtain ⟨⟨hr, nh0⟩, g1, e1, h⟩ := bindC_some h
    obtain ⟨⟨tl, nt0⟩, g2, e2, h⟩ := bindC_some h
    obtain ⟨u, g3, e3, h⟩ := bindC_some h
    have h' : some ((nh0, nt0), g3) = some ((nh, nt), g') := h
    cases h'
    simp only [flattenNeed] at hnd hreg
    obtain ⟨hrn, hnd0⟩ := List.nodup_cons.1 hnd
    obtain ⟨hndh, hndt, n3⟩ := List.nodup_append.1 hnd0
    have hrN : r < g.re := hreg r (List.mem_cons_self ..)
    have hregh : ∀ z ∈ flattenNeed h0, z < g.re := fun z hz =>
      hreg z (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
    have hregt : ∀ z ∈ flattenNeed t0, z < g.re := fun z hz =>
      hreg z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))
    obtain ⟨Kh, M1, P1, hh⟩ := mustAt_specL e1 hd hregh
    have hd1 : g1.drop = false := by rw [P1.drop]; exact hd
    have hle1 := P1.re_le
    have hregt1 : ∀ z ∈ flattenNeed t0, z < g1.re := fun z hz => Nat.lt_of_lt_of_le (hregt z hz) hle1
    obtain ⟨Kt, M2, P2, ht⟩ := mustAt_specL e2 hd1 hregt1
    have hd2 : g2.drop = false := by rw [P2.drop]; exact hd1
    have hle2 := P2.re_le
    have hr3 : g'.re = g2.re := addOps_re e3
    have P3 := prep_addOps g2 g' o [Pole.con hr tl r] hd2 e3
    obtain ⟨hh1, hh2, hh3, _⟩ := M1.facts
    obtain ⟨ht1, ht2, ht3, _⟩ := M2.facts
    have hne : hr ≠ tl := by
      intro e
      rcases hh1 with a | a <;> rcases ht1 with b | b
      · exact n3 hr a tl b e
      · have := hregh hr a; omega
      · have := hregt tl b; omega
      · omega
    have hhrt : hr ∉ flattenNeed t0 := fun e => by
      rcases hh1 with a | a
      · exact n3 hr a hr e rfl
      · have := hregt hr e; omega
    have htlh : tl ∉ flattenNeed h0 := fun e => by
      rcases ht1 with b | b
      · exact n3 tl e tl b rfl
      · have := hregh tl e; omega
    refine ⟨Pole.con hr tl r :: (Kt ++ Kh), SplitL.both r M1 (M2.mono hle1) hne,
      ((P1.trans P2).trans P3).congr (fun y => by by_cases hy : y = o <;> simp [hy]), ?_, fun z hz => ?_,
      fun p hp x hx => ?_⟩
    · refine List.nodup_append.2 ⟨M1.nodup hndh hregh, M2.nodup hndt hregt1, fun a ha b hb e => ?_⟩
      subst e
      rcases hh3 a ha with rfl | ha' <;> rcases ht3 a hb with hb' | hb'
      · exact hne hb'
      · exact hhrt hb'
      · exact htlh (hb' ▸ ha')
      · exact n3 a ha' a hb' rfl
    · rw [hr3]
      rcases List.mem_append.1 hz with hz | hz
      · rcases hh3 z hz with rfl | h'
        · omega
        · have := hregh z h'; omega
      · rcases ht3 z hz with rfl | h'
        · omega
        · have := hregt z h'; omega
    · rw [hr3]
      rcases List.mem_cons.1 hp with rfl | hp
      · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · rcases List.mem_append.1 hp with hp | hp
        · rcases ht2 p hp x hx with rfl | h'
          · omega
          · have := hregt x h'; omega
        · rcases hh2 p hp x hx with rfl | h'
          · omega
          · have := hregh x h'; omega

/-- `+split-sure` that gives: the looks split and the need split. -/
theorem splitSure_some {sur sh st : Sure LS} {o : Nat} {g g' : Gen TM}
    (h : splitSure sur o g = some ((sh, st), g')) :
    splitLok sur.lok = some (sh.lok, st.lok) ∧ splitNeed sur.ned o g = some ((sh.ned, st.ned), g') := by
  unfold splitSure at h
  cases hk : splitLok sur.lok with
  | none => rw [hk] at h; cases h
  | some ll =>
    obtain ⟨lh, lt⟩ := ll
    rw [hk] at h
    simp only [Option.bind_some] at h
    cases hn : splitNeed sur.ned o g with
    | none => rw [hn] at h; cases h
    | some r =>
      obtain ⟨⟨nh, nt⟩, g1⟩ := r
      rw [hn] at h
      have h' : some (((⟨nh, lh⟩ : Sure LS), (⟨nt, lt⟩ : Sure LS)), g1) = some ((sh, st), g') := h
      cases h'
      exact ⟨rfl, rfl⟩

/-! ## 6. One `+split-sure` as an equation of runs -/

set_option maxHeartbeats 1600000 in
/-- **One split**: `+split-sure` (Hoon line 6440) of the sure need `sur` at the block `o`, which is no soft
label.  The state after is well formed, with the ops in front of the block; the halves name registers of the
need or new ones, none twice.  The run of the state after, with the requests of the halves about `x` and `y`, is
the run of the state before with the request of the need about `[x y]`, in the form `splitForm fh ft`; the other
requests (`L1`, `L2` and those of the other frames) name other registers. -/
theorem split_step {s : GenSf TM} {gb : Gen TM} {o : Nat} {sur sh st : Sure LS} (hok : StOK s)
    (hs : splitSure sur o s.g = some ((sh, st), gb)) (hlax : laxIn false sur.ned = true)
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < s.g.re)
    (hnc : ∀ x ∈ flattenNeed sur.ned, HoonMap.get s.g.cond x = none)
    (hto : HoonMap.get s.sofp o = none) (hts : HoonMap.get s.soft o = none)
    (hpo : ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ o ∧ c.last ≠ o) :
    ∃ K, SplitL s.g.re sur.ned sh.ned st.ned K ∧ splitLok sur.lok = some (sh.lok, st.lok) ∧
    Prep (at1 o K) s.g gb ∧ StOK ⟨gb, s.soft, s.sofp⟩ ∧
    (flattenNeed sh.ned ++ flattenNeed st.ned).Nodup ∧
    (∀ z ∈ flattenNeed sh.ned ++ flattenNeed st.ned, z < gb.re) ∧
    (∀ x, HoonMap.get (unpM gb) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, at1 o K x ++ b.body, b.fin⟩) ∧
    ∀ {σ : Type} (w : World σ) (o0 : Nat) (x y : Noun) (fh ft : Form) (L1 L2 : List Req),
      HoonMap.get s.soft o0 = none →
      (∃ b, HoonMap.get (unpM s.g) o0 = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ flattenNeed sur.ned) →
      RunS (gul := gul) w ⟨gb, s.soft, s.sofp⟩ (jmp0 o0) (L1 ++ ⟨o, sh, x, fh⟩ :: ⟨o, st, y, ft⟩ :: L2) =
        RunS (gul := gul) w s (jmp0 o0) (L1 ++ ⟨o, sur, Noun.cell x y, splitForm fh ft sur.ned⟩ :: L2) := by
  obtain ⟨hl, hn⟩ := splitSure_some hs
  obtain ⟨K, S, P0, hndn, hregn, hKr⟩ := splitNeed_specL hn hok.nodrop hnd hlt
  have P : Prep (at1 o K) s.g gb := P0
  have hcK : ∀ x, ∀ p ∈ at1 o K x, ∀ y ∈ Opt.poleRegs p, p ∈ K := fun x p hp y _ => by
    unfold at1 at hp
    by_cases hx : x = o
    · rw [if_pos hx] at hp; exact hp
    · rw [if_neg hx] at hp; cases hp
  have hunp := unpM_prep P (fun x p hp y hy => by
    rcases S.kregs p (hcK x p hp y hy) y hy with h | h
    · exact hnc y h
    · exact cond_none_of_ge hok h)
  have hok' : StOK ⟨gb, s.soft, s.sofp⟩ := StOK_prep hok P (fun x p hp y hy => hKr p (hcK x p hp y hy) y hy) (NoPl.at1 hts hpo)
  refine ⟨K, S, hl, P, hok', hndn, hregn, hunp, ?_⟩
  intro σ w o0 x y fh ft L1 L2 hso hb hctx
  generalize hF : splitForm fh ft sur.ned = F
  have hA : ∀ q ∈ L1, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ flattenNeed sur.ned :=
    fun q hq z hz => hctx q (by simp [hq]) z hz
  have e1 : ReqEq (L1 ++ (⟨o, sh, x, fh⟩ : Req) :: ⟨o, st, y, ft⟩ :: L2)
      ((⟨o, sh, x, fh⟩ : Req) :: ⟨o, st, y, ft⟩ :: (L1 ++ L2)) :=
    ReqEq.swap3 (A := L1) (B := [⟨o, sh, x, fh⟩, ⟨o, st, y, ft⟩]) L2 (fun q hq e he z hz hz' => by
      obtain ⟨h1, h2⟩ := hA q hq z hz
      have h3 : z ∈ flattenNeed sh.ned ++ flattenNeed st.ned := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        · exact List.mem_append_left _ hz'
        · exact List.mem_append_right _ hz'
      rcases S.regs z h3 with h4 | h4
      · exact h2 h4
      · omega)
  have e2 : ReqEq (L1 ++ (⟨o, sur, Noun.cell x y, F⟩ : Req) :: L2)
      ((⟨o, sur, Noun.cell x y, F⟩ : Req) :: (L1 ++ L2)) :=
    ReqEq.swap3 (A := L1) (B := [⟨o, sur, Noun.cell x y, F⟩]) L2 (fun q hq e he z hz hz' => by
      simp only [List.mem_singleton] at he
      subst he
      exact (hA q hq z hz).2 hz')
  rw [RunS_reqEq (s := ⟨gb, s.soft, s.sofp⟩) w _ e1
      (by show labs s _ = labs s _; simp [labs, List.filter_cons, hto]),
    RunS_reqEq w _ e2 (by simp [labs, List.filter_cons, hto])]
  have claim : ∀ x0 (st0 : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' →
      EntryRel w.O gul s.g.re (fun _ => True) (at1 o K x0) st0 tr
        (fills a ((((⟨o, sur, Noun.cell x y, F⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0))) a'
        ((((⟨o, sh, x, fh⟩ : Req) :: ⟨o, st, y, ft⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0)) := by
    intro x0 st0 tr a a' hAg
    by_cases hx : x0 = o
    · subst hx
      rw [show at1 x0 K x0 = K from if_pos rfl]
      have f1 : (((⟨x0, sur, Noun.cell x y, F⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0) =
          ⟨x0, sur, Noun.cell x y, F⟩ :: ((L1 ++ L2) ++ w.frames).filter (·.o == x0) :=
        filter_cons_eq (⟨x0, sur, Noun.cell x y, F⟩ : Req) _
      have f2 : (((⟨x0, sh, x, fh⟩ : Req) :: ⟨x0, st, y, ft⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0) =
          ⟨x0, sh, x, fh⟩ :: ⟨x0, st, y, ft⟩ :: ((L1 ++ L2) ++ w.frames).filter (·.o == x0) :=
        (filter_cons_eq (⟨x0, sh, x, fh⟩ : Req) _).trans (congrArg _ (filter_cons_eq (⟨x0, st, y, ft⟩ : Req) _))
      rw [f1, f2]
      subst hF
      exact split_entry S hnd hlt hlax hl x y x0 fh ft _
        (fun q hq z hz => hctx q (List.mem_filter.1 hq).1 z hz) w.O gul st0 tr a a' hAg
    · rw [show at1 o K x0 = [] from if_neg hx]
      have f1 : (((⟨o, sur, Noun.cell x y, F⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0) =
          ((L1 ++ L2) ++ w.frames).filter (·.o == x0) :=
        filter_cons_ne (q := (⟨o, sur, Noun.cell x y, F⟩ : Req)) (Ne.symm hx)
      have f2 : (((⟨o, sh, x, fh⟩ : Req) :: ⟨o, st, y, ft⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0) =
          ((L1 ++ L2) ++ w.frames).filter (·.o == x0) :=
        (filter_cons_ne (q := (⟨o, sh, x, fh⟩ : Req)) (Ne.symm hx)).trans
          (filter_cons_ne (q := (⟨o, st, y, ft⟩ : Req)) (Ne.symm hx))
      rw [f1, f2]
      exact entryRel_same w.O gul st0 tr rfl hAg
  have hcd : gb.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
  exact RunS_prep (gul := gul) (s := s) (s' := ⟨gb, s.soft, s.sofp⟩) hok (Stable.true _) (at1 o K) hunp rfl rfl
    (fun k _ => by show HoonMap.get gb.cond k = _; rw [hcd])
    (fun x0 e he => if_neg (fun h => by rw [h, hts] at he; cases he)) o0 hb hso w _ _
    (labsU_of_labs (by show labs s _ = labs s _; simp [labs, List.filter_cons, hto]))
    (fun q hq z hz => by
      have hq' := (List.mem_filter.1 hq).1
      simp only [List.cons_append, List.mem_cons] at hq'
      rcases hq' with rfl | hq'
      · exact hlt z hz
      · exact (hctx q hq' z hz).1)
    (fun x0 _ st0 tr a a' hAg _ => claim x0 st0 tr a a' hAg)
    (claim o0 w.st w.trace w.store w.store (Agree.refl _ _))

/-! ## 7. A list of splits -/

/-- One split of `+split`: at the block `o`, the sure need `sur` gives the halves `sh` and `st`. -/
structure Spt where
  o : Nat
  sur : Sure LS
  sh : Sure LS
  st : Sure LS

/-- The requests of the halves at a split. -/
def Spt.news (x y : Noun) (fh ft : Form) (t : Spt) : List Req := [⟨t.o, t.sh, x, fh⟩, ⟨t.o, t.st, y, ft⟩]
/-- The request of the need that is split, in the form that the split leaves. -/
def Spt.old (x y : Noun) (fh ft : Form) (t : Spt) : Req :=
  ⟨t.o, t.sur, Noun.cell x y, splitForm fh ft t.sur.ned⟩
/-- The registers of the need of a split. -/
def Spt.regs (t : Spt) : List Nat := flattenNeed t.sur.ned
/-- The registers of the halves. -/
def Spt.nregs (t : Spt) : List Nat := flattenNeed t.sh.ned ++ flattenNeed t.st.ned

/-- The states of the splits `T`, one after another: `+split-sure` at each block. -/
inductive Spl : Gen TM → Gen TM → List Spt → Prop
  | nil (g : Gen TM) : Spl g g []
  | cons {g gb g' : Gen TM} {t : Spt} {T : List Spt} (step : splitSure t.sur t.o g = some ((t.sh, t.st), gb))
      (rest : Spl gb g' T) : Spl g g' (t :: T)

set_option maxHeartbeats 1600000 in
/-- **The law of a list of splits.**  The state after is well formed, with ops in front of the blocks of the
splits only.  The halves name registers of the needs they split or new ones, none twice.  The run of the state
after under the requests of the halves about `x` and `y` is the run of the state before under the requests of the
needs about `[x y]`; the other requests (`L1`, `L2` and those of the other frames) name other registers. -/
theorem spl_law : ∀ (T : List Spt) {s : GenSf TM} {g' : Gen TM}, Spl s.g g' T → StOK s →
    (∀ t ∈ T, laxIn false t.sur.ned = true) →
    (T.flatMap Spt.regs).Nodup → (∀ x ∈ T.flatMap Spt.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Spt.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    ∃ KK : Nat → List Pole, StOK ⟨g', s.soft, s.sofp⟩ ∧ Prep KK s.g g' ∧
    (∀ x, HoonMap.get (unpM g') x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, KK x ++ b.body, b.fin⟩) ∧
    (∀ x, (∀ t ∈ T, t.o ≠ x) → KK x = []) ∧
    (T.flatMap Spt.nregs).Nodup ∧
    (∀ t ∈ T, ∀ x ∈ t.nregs, x < g'.re ∧ (s.g.re ≤ x ∨ x ∈ t.regs)) ∧
    (∀ t ∈ T, splitLok t.sur.lok = some (t.sh.lok, t.st.lok)) ∧
    ∀ {σ : Type} (w : World σ) (o : Nat) (x y : Noun) (fh ft : Form) (L1 L2 : List Req),
      HoonMap.get s.soft o = none →
      (∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ T.flatMap Spt.regs) →
      RunS (gul := gul) w ⟨g', s.soft, s.sofp⟩ (jmp0 o) (L1 ++ (T.flatMap (Spt.news x y fh ft) ++ L2)) =
        RunS (gul := gul) w s (jmp0 o) (L1 ++ (T.map (Spt.old x y fh ft) ++ L2))
  | [], s, g', M, hok, _, _, _, _, _, _ => by
    cases M
    refine ⟨fun _ => [], hok, Prep.refl s.g, fun x => ?_, fun _ _ => rfl, List.nodup_nil,
      (fun t ht => by cases ht), (fun t ht => by cases ht), fun w o x y fh ft L1 L2 _ _ _ => rfl⟩
    cases HoonMap.get (unpM s.g) x <;> rfl
  | t :: T, s, g', M, hok, hlax, hnd, hlt, hnc, hT, hPl => by
    cases M with
    | @cons _ gb _ _ _ step rest =>
    have hnd' : (t.regs ++ T.flatMap Spt.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hlt2 : ∀ x ∈ T.flatMap Spt.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    obtain ⟨K, S, hl, P, hok1, hndn, hregn, hunp1, hrun1⟩ := split_step (gul := gul) hok step (hlax t (by simp)) nd1 hlt1
      (fun x hx => hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx))
      (hT t (by simp)).1 (hT t (by simp)).2 (hPl t (by simp))
    have hre1 := P.re_le
    have hcd : gb.cond = s.g.cond := by
      have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
    obtain ⟨KK, hok', P', hunp', hKK, nN, rN, lN, hrun⟩ := spl_law T (s := ⟨gb, s.soft, s.sofp⟩) rest hok1
      (fun t' ht' => hlax t' (List.mem_cons_of_mem _ ht')) nd2
      (fun x hx => by have := hlt2 x hx; show x < gb.re; omega)
      (fun x hx => by
        show HoonMap.get gb.cond x = none
        rw [hcd]; exact hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
      (fun t' ht' => hT t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => hPl t' (List.mem_cons_of_mem _ ht'))
    have hre3 : gb.re ≤ g'.re := P'.re_le
    have hreg1 : ∀ x ∈ t.nregs, x < gb.re ∧ (x ∈ t.regs ∨ s.g.re ≤ x) := fun x hx => ⟨hregn x hx, S.regs x hx⟩
    refine ⟨fun x => KK x ++ at1 t.o K x, hok', P.trans P', fun x => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hunp' x, hunp1 x]
      cases HoonMap.get (unpM s.g) x with
      | none => rfl
      | some b =>
        show some (⟨b.par, KK x ++ (at1 t.o K x ++ b.body), b.fin⟩ : Blob) =
          some ⟨b.par, (KK x ++ at1 t.o K x) ++ b.body, b.fin⟩
        rw [List.append_assoc]
    · show KK x ++ at1 t.o K x = []
      rw [hKK x (fun t' ht' => hx t' (List.mem_cons_of_mem _ ht')),
        show at1 t.o K x = [] from if_neg (fun e => hx t (by simp) e.symm)]
      rfl
    · show (t.nregs ++ T.flatMap Spt.nregs).Nodup
      refine List.nodup_append.2 ⟨hndn, nN, fun x hx y hy e => ?_⟩
      subst e
      obtain ⟨t', ht', hy'⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, h2⟩ := rN t' ht' x hy'
      obtain ⟨h0, h1⟩ := hreg1 x hx
      rcases h2 with h2 | h2
      · have : gb.re ≤ x := h2
        omega
      · have hxT : x ∈ T.flatMap Spt.regs := List.mem_flatMap.2 ⟨t', ht', h2⟩
        rcases h1 with h1 | h1
        · exact nd3 x h1 x hxT rfl
        · have := hlt2 x hxT; omega
    · intro t' ht' x hx
      rcases List.mem_cons.1 ht' with rfl | ht'
      · obtain ⟨h0, h1⟩ := hreg1 x hx
        exact ⟨by omega, h1.symm⟩
      · obtain ⟨h1, h2⟩ := rN t' ht' x hx
        refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · have : gb.re ≤ x := h2
          exact Or.inl (by omega)
        · exact Or.inr h2
    · intro t' ht'
      rcases List.mem_cons.1 ht' with rfl | ht'
      · exact hl
      · exact lN t' ht'
    · intro σ w o x y fh ft L1 L2 hsf hb hctx
      obtain ⟨b, hb1, hb2⟩ := hb
      have hctx1 : ∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ t.regs ∧
          z ∉ T.flatMap Spt.regs := fun q hq z hz => by
        obtain ⟨h1, h2⟩ := hctx q hq z hz
        rw [List.flatMap_cons] at h2
        exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩
      have r2 := hrun w o x y fh ft (L1 ++ t.news x y fh ft) L2 hsf
        ⟨⟨b.par, at1 t.o K o ++ b.body, b.fin⟩, by rw [hunp1 o, hb1]; rfl, hb2⟩
        (fun q hq z hz => by
          show z < gb.re ∧ _
          simp only [List.mem_append] at hq
          rcases hq with ((hq | hq) | hq) | hq
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩
          · have hz' : z ∈ t.nregs := by
              simp only [Spt.news, List.mem_cons, List.mem_nil_iff, or_false] at hq
              rcases hq with rfl | rfl
              · exact List.mem_append_left _ hz
              · exact List.mem_append_right _ hz
            obtain ⟨h0, h1⟩ := hreg1 z hz'
            refine ⟨h0, fun h2 => ?_⟩
            rcases h1 with h1 | h1
            · exact nd3 z h1 z h2 rfl
            · have := hlt2 z h2; omega
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩)
      have r1 := hrun1 w o x y fh ft L1 (T.map (Spt.old x y fh ft) ++ L2) hsf ⟨b, hb1, hb2⟩
        (fun q hq z hz => by
          simp only [List.mem_append] at hq
          rcases hq with (hq | hq | hq) | hq
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨h1, h2⟩
          · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hq
            have hzT : z ∈ T.flatMap Spt.regs := List.mem_flatMap.2 ⟨t', ht', hz⟩
            exact ⟨hlt2 z hzT, fun h => nd3 z h z hzT rfl⟩
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨h1, h2⟩
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨h1, h2⟩)
      have e1 : L1 ++ (List.flatMap (Spt.news x y fh ft) (t :: T) ++ L2) =
          (L1 ++ t.news x y fh ft) ++ (T.flatMap (Spt.news x y fh ft) ++ L2) := by simp
      have e2 : (L1 ++ t.news x y fh ft) ++ (T.map (Spt.old x y fh ft) ++ L2) =
          L1 ++ ⟨t.o, t.sh, x, fh⟩ :: ⟨t.o, t.st, y, ft⟩ :: (T.map (Spt.old x y fh ft) ++ L2) := by
        simp [Spt.news]
      have e3 : L1 ++ (List.map (Spt.old x y fh ft) (t :: T) ++ L2) =
          L1 ++ ⟨t.o, t.sur, Noun.cell x y, splitForm fh ft t.sur.ned⟩ :: (T.map (Spt.old x y fh ft) ++ L2) := by
        simp [Spt.old]
      rw [e1, r2, e2, r1, e3]

/-! ## 8. `+split` of a need with no soft entry, as a list of splits -/

/-- The block and the sure need of each entry. -/
def entKeys (es : List (LazyEnt LS)) : List (Nat × Sure LS) := es.map fun e => (e.o, e.sure)

/-- The gate of `+split` at an entry that is no soft label is `+split-sure` at its block. -/
theorem splitEntS_plain {e : LazyEnt LS} {s s' : GenSf TM} {b c : List (LazyEnt LS)}
    (h : splitEntS e s = some ((b, c), s')) (hn : HoonMap.get s.sofp e.o = none) :
    ∃ sh st g1, splitSure e.sure e.o s.g = some ((sh, st), g1) ∧ s' = ⟨g1, s.soft, s.sofp⟩ ∧
      b = entIf e.o e.way sh ∧ c = entIf e.o e.way st := by
  unfold splitEntS at h
  obtain ⟨sof, s1, h1, h⟩ := bind_some h
  have h1' : some (HoonMap.get s.sofp e.o, s) = some (sof, s1) := h1
  rw [hn] at h1'
  cases h1'
  have h' : liftS (splitEnt e) s = some ((b, c), s') := h
  obtain ⟨g1, hg, rfl⟩ := liftS_some h'
  unfold splitEnt at hg
  obtain ⟨⟨sh, st⟩, g2, e1, hg⟩ := bindC_some hg
  have hg2 : some ((entIf e.o e.way sh, entIf e.o e.way st), g2) = some ((b, c), g1) := hg
  cases hg2
  exact ⟨sh, st, _, e1, rfl, rfl, rfl⟩

theorem entKeys_entIf (o : Nat) (way : LazyWay) (sur : Sure LS) (rest : List (LazyEnt LS)) :
    entKeys (entIf o way sur ++ rest) = (if sureEmpty sur then [] else [(o, sur)]) ++ entKeys rest := by
  unfold entIf entKeys
  cases sureEmpty sur <;> rfl

/-- **The walk of `+split` over entries that are no soft labels** is a list of splits, one per entry at its
block; the halves handed back are the halves that ask for something, in the order of the entries. -/
theorem spinSplit_spl : ∀ (es : List (LazyEnt LS)) {s s' : GenSf TM} {hs ts : List (List (LazyEnt LS))},
    spinSplit splitEntS es s = some ((hs, ts), s') → (∀ e ∈ es, HoonMap.get s.sofp e.o = none) →
    s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ ∃ T, Spl s.g s'.g T ∧
      T.map (fun t => (t.o, t.sur)) = entKeys es ∧
      entKeys hs.flatten = (T.filter fun t => !sureEmpty t.sh).map (fun t => (t.o, t.sh)) ∧
      entKeys ts.flatten = (T.filter fun t => !sureEmpty t.st).map (fun t => (t.o, t.st))
  | [], s, s', hs, ts, h, _ => by
    have h' : some ((([] : List (List (LazyEnt LS))), ([] : List (List (LazyEnt LS)))), s) = some ((hs, ts), s') := h
    cases h'
    exact ⟨rfl, rfl, [], Spl.nil _, rfl, rfl, rfl⟩
  | e :: es, s, s', hs, ts, h, hn => by
    have h0 : (splitEntS e >>= fun bc => spinSplit splitEntS es >>= fun r =>
        (pure (bc.1 :: r.1, bc.2 :: r.2) : CMS TM _)) s = some ((hs, ts), s') := h
    obtain ⟨⟨b, c⟩, s1, h1, h⟩ := bind_some h0
    obtain ⟨⟨bs, cs⟩, s2, h2, h⟩ := bind_some h
    have h' : some ((b :: bs, c :: cs), s2) = some ((hs, ts), s') := h
    cases h'
    obtain ⟨sh, st, g1, hsp, rfl, rfl, rfl⟩ := splitEntS_plain h1 (hn e (by simp))
    obtain ⟨i1, i2, T, M, k1, k2, k3⟩ := spinSplit_spl es h2 (fun e' he' => hn e' (List.mem_cons_of_mem _ he'))
    refine ⟨i1, i2, ⟨e.o, e.sure, sh, st⟩ :: T, Spl.cons hsp M, ?_, ?_, ?_⟩
    · show (e.o, e.sure) :: T.map (fun t => (t.o, t.sur)) = (e.o, e.sure) :: entKeys es
      rw [k1]
    · show entKeys (entIf e.o e.way sh ++ bs.flatten) = _
      rw [entKeys_entIf, k2, List.filter_cons]
      cases sureEmpty sh <;> rfl
    · show entKeys (entIf e.o e.way st ++ cs.flatten) = _
      rw [entKeys_entIf, k3, List.filter_cons]
      cases sureEmpty st <;> rfl

/-- **`+split`** (Hoon line 6499) of a need with no entry at a soft label: a new block that hops to the `then`
of the `next`, the split of the sure need at it, and the split of each entry at its block. -/
theorem splitLS_spl {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (hN : NoSoftEnt s nex.laz) :
    o = s.g.bo ∧ s'.soft = s.soft ∧ s'.sofp = s.sofp ∧
    ∃ T, Spl (hopS s nex.th).g s'.g (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T) ∧
      T.map (fun t => (t.o, t.sur)) = entKeys nex.laz.ents ∧
      entKeys hed.ents = (T.filter fun t => !sureEmpty t.sh).map (fun t => (t.o, t.sh)) ∧
      entKeys tel.ents = (T.filter fun t => !sureEmpty t.st).map (fun t => (t.o, t.st)) := by
  unfold splitLS at h
  obtain ⟨o1, s1, he, h⟩ := bind_some h
  rw [emit_eq s _ hok.nodrop] at he
  cases he
  obtain ⟨⟨hd, tl⟩, s2, hl, h⟩ := bind_some h
  have h' : some ((hd, tl, s.g.bo), s2) = some ((hed, tel, o), s') := h
  cases h'
  unfold splitLoopS at hl
  obtain ⟨⟨sh, st⟩, s3, h1, hl⟩ := bind_some hl
  obtain ⟨g1, hg, rfl⟩ := liftS_some h1
  have hl : (if nex.laz.ents.isEmpty = true then
        (pure ((⟨sh, []⟩ : Lazy LS), (⟨st, []⟩ : Lazy LS)) : CMS TM (Lazy LS × Lazy LS))
      else (spinSplit splitEntS nex.laz.ents >>= fun r =>
        (pure ((⟨sh, r.1.flatten⟩ : Lazy LS), (⟨st, r.2.flatten⟩ : Lazy LS)) : CMS TM _)))
      (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = some ((hed, tel), s') := hl
  by_cases hE : nex.laz.ents.isEmpty = true
  · rw [if_pos hE] at hl
    have hl' : some (((⟨sh, []⟩ : Lazy LS), (⟨st, []⟩ : Lazy LS)),
        (⟨g1, s.soft, s.sofp⟩ : GenSf TM)) = some ((hed, tel), s') := hl
    cases hl'
    have he0 : nex.laz.ents = [] := List.isEmpty_iff.1 hE
    exact ⟨rfl, rfl, rfl, [], Spl.cons hg (Spl.nil _), by rw [he0]; rfl, rfl, rfl⟩
  · rw [if_neg hE] at hl
    have hl2 : (spinSplit splitEntS nex.laz.ents >>= fun r =>
        (pure ((⟨sh, r.1.flatten⟩ : Lazy LS), (⟨st, r.2.flatten⟩ : Lazy LS)) : CMS TM _))
        (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = some ((hed, tel), s') := hl
    obtain ⟨⟨hs, ts⟩, s4, h2, hl⟩ := bind_some hl2
    have hl' : some (((⟨sh, hs.flatten⟩ : Lazy LS), (⟨st, ts.flatten⟩ : Lazy LS)), s4) = some ((hed, tel), s') := hl
    cases hl'
    obtain ⟨i1, i2, T, M, k1, k2, k3⟩ := spinSplit_spl nex.laz.ents h2 hN
    exact ⟨rfl, i1, i2, T, Spl.cons hg M, k1, k2, k3⟩

/-! ## 9. (SPLIT): the law of `+split` for a need with no soft entry -/

/-- One form for all the needs of a list of splits: at each register, the form of the split that names it. -/
def splitFormL (fh ft : Form) : List Spt → Form
  | [] => fh
  | t :: T => pickF t.regs (splitForm fh ft t.sur.ned) (splitFormL fh ft T)

theorem splitFormL_in (fh ft : Form) : ∀ (T : List Spt), (T.flatMap Spt.regs).Nodup → ∀ t ∈ T, ∀ z ∈ t.regs,
    (splitForm fh ft t.sur.ned).isWhole z = (splitFormL fh ft T).isWhole z ∧
    (splitForm fh ft t.sur.ned).rest z = (splitFormL fh ft T).rest z
  | [], _, t, ht, _, _ => by cases ht
  | t0 :: T, hnd, t, ht, z, hz => by
    have hnd' : (t0.regs ++ T.flatMap Spt.regs).Nodup := hnd
    obtain ⟨_, nd2, nd3⟩ := List.nodup_append.1 hnd'
    show _ = (pickF t0.regs (splitForm fh ft t0.sur.ned) (splitFormL fh ft T)).isWhole z ∧
      _ = (pickF t0.regs (splitForm fh ft t0.sur.ned) (splitFormL fh ft T)).rest z
    rcases List.mem_cons.1 ht with e | ht
    · rw [e] at hz ⊢
      obtain ⟨a, b⟩ := pickF_in t0.regs (splitForm fh ft t0.sur.ned) (splitFormL fh ft T) hz
      exact ⟨a.symm, b.symm⟩
    · obtain ⟨a, b⟩ := pickF_out t0.regs (splitForm fh ft t0.sur.ned) (splitFormL fh ft T)
        (fun h => nd3 z h z (List.mem_flatMap.2 ⟨t, ht, hz⟩) rfl)
      obtain ⟨c, d⟩ := splitFormL_in fh ft T nd2 t ht z hz
      exact ⟨c.trans a.symm, d.trans b.symm⟩

/-- Requests of the same needs about the same noun, in forms that are the same on the registers of each. -/
theorem reqEq_forms (c : Noun) (F : Spt → Form) (f' : Form) : ∀ (T : List Spt),
    (∀ t ∈ T, ∀ z ∈ t.regs, (F t).isWhole z = f'.isWhole z ∧ (F t).rest z = f'.rest z) →
    ReqEq (T.map fun t => (⟨t.o, t.sur, c, F t⟩ : Req)) (T.map fun t => (⟨t.o, t.sur, c, f'⟩ : Req))
  | [], _ => ReqEq.refl _
  | t :: T, h => by
    show ReqEq ((⟨t.o, t.sur, c, F t⟩ : Req) :: T.map fun t => (⟨t.o, t.sur, c, F t⟩ : Req))
      ((⟨t.o, t.sur, c, f'⟩ : Req) :: T.map fun t => (⟨t.o, t.sur, c, f'⟩ : Req))
    exact ReqEq.cons_fill rfl (fun m => fillReq_congr m _ _ _ _ _ _ (h t (by simp)))
      (reqEq_forms c F f' T (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')))

/-- Requests that do nothing can be left out. -/
theorem reqEq_filter (p : Req → Bool) : ∀ (L : List Req),
    (∀ q ∈ L, p q = false → ∀ m, fillReq m q = some m) → ReqEq (L.filter p) L
  | [], _ => ReqEq.refl _
  | q :: L, h => by
    have ih := reqEq_filter p L (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    rw [List.filter_cons]
    cases hp : p q with
    | true =>
      show ReqEq (q :: L.filter p) (q :: L)
      exact ReqEq.cons_fill rfl (fun _ => rfl) ih
    | false =>
      show ReqEq (L.filter p) (q :: L)
      exact ih.trans (ReqEq.drop_nop q L (h q (by simp) hp)).symm

theorem perm_news (x y : Noun) (fh ft : Form) : ∀ (T : List Spt),
    (T.flatMap (Spt.news x y fh ft)).Perm
      ((T.map fun t => (⟨t.o, t.sh, x, fh⟩ : Req)) ++ (T.map fun t => (⟨t.o, t.st, y, ft⟩ : Req)))
  | [] => List.Perm.refl _
  | t :: T => by
    show ((⟨t.o, t.sh, x, fh⟩ : Req) :: ⟨t.o, t.st, y, ft⟩ :: T.flatMap (Spt.news x y fh ft)).Perm
      ((⟨t.o, t.sh, x, fh⟩ : Req) :: ((T.map fun t => (⟨t.o, t.sh, x, fh⟩ : Req)) ++
        (⟨t.o, t.st, y, ft⟩ : Req) :: (T.map fun t => (⟨t.o, t.st, y, ft⟩ : Req))))
    exact (((perm_news x y fh ft T).cons _).trans List.perm_middle.symm).cons _

theorem regsOf_news (x y : Noun) (fh ft : Form) : ∀ T : List Spt,
    regsOf (T.flatMap (Spt.news x y fh ft)) = T.flatMap Spt.nregs
  | [] => rfl
  | t :: T => by
    rw [List.flatMap_cons, List.flatMap_cons, regsOf_append, regsOf_news x y fh ft T]
    congr 1
    simp [regsOf, Spt.news, Spt.nregs]

theorem entries_keys (v : Noun) (l : Lazy LS) (f : Form) :
    entries v l f = (entKeys l.ents).map fun p => (⟨p.1, p.2, v, f⟩ : Req) := by
  unfold entries entKeys
  rw [List.map_map]
  rfl

theorem flatMap_filter_nil {α β : Type} (p : α → Bool) (f : α → List β) : ∀ (L : List α),
    (∀ a ∈ L, p a = false → f a = []) → (L.filter p).flatMap f = L.flatMap f
  | [], _ => rfl
  | a :: L, h => by
    have ih := flatMap_filter_nil p f L (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    rw [List.filter_cons]
    cases hp : p a with
    | true =>
      show (a :: L.filter p).flatMap f = _
      rw [List.flatMap_cons, List.flatMap_cons, ih]
    | false =>
      show (L.filter p).flatMap f = _
      rw [List.flatMap_cons, h a (by simp) hp, ih]
      rfl

theorem perm_flatMap_append {α β : Type} (f g : α → List β) : ∀ (L : List α),
    (L.flatMap f ++ L.flatMap g).Perm (L.flatMap fun a => f a ++ g a)
  | [] => List.Perm.refl _
  | a :: L => by
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons]
    have ih := perm_flatMap_append f g L
    have e1 : ((f a ++ L.flatMap f) ++ (g a ++ L.flatMap g)).Perm ((f a ++ g a) ++ (L.flatMap f ++ L.flatMap g)) :=
      perm_4 _ _ _ _
    exact e1.trans (List.Perm.append_left _ ih)

theorem sureEmpty_ned {sur : Sure LS} (h : sureEmpty sur = true) : sur.ned = Need.none := by
  unfold sureEmpty at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The registers of a need handed back by `+split`: those of the halves of its splits. -/
theorem regs_half (sel : Spt → Sure LS) (l : Lazy LS) (t0 : Spt) (T : List Spt) (h0 : l.sure = sel t0)
    (k : entKeys l.ents = (T.filter fun t => !sureEmpty (sel t)).map (fun t => (t.o, sel t))) :
    lazyRegs l = (t0 :: T).flatMap fun t => flattenNeed (sel t).ned := by
  rw [lazyRegs_eq, entries_keys, k, List.flatMap_cons, h0]
  congr 1
  unfold regsOf
  rw [List.map_map, List.flatMap_map]
  exact flatMap_filter_nil _ (fun t => flattenNeed (sel t).ned) T (fun t _ ht => by
    have : sureEmpty (sel t) = true := by simpa using ht
    rw [sureEmpty_ned this]; rfl)

/-- What `+split` hands back, from the state `s` to `s'` with the needs `hed` and `tel` of the halves at the
new block `o`. -/
structure SplitPost (s s' : GenSf TM) (nex : NextL LS) (hed tel : Lazy LS) (o : Nat) (gul : Noun := A 0) : Prop where
  ok : StOK s'
  soft : s'.soft = s.soft
  sofp : s'.sofp = s.sofp
  o_eq : o = s.g.bo
  bo_eq : s'.g.bo = s.g.bo + 1
  re_le : s.g.re ≤ s'.g.re
  cond_eq : s'.g.cond = s.g.cond
  tags : s'.g.tags = s.g.tags
  /-- frame: an old block that holds no entry of the need has the same open code -/
  frame : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) nex.laz whole, q.o ≠ x) →
    HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  /-- every old block stays, with its parameters -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par
  /-- `o` is a new block without parameters -/
  o_blk : ∃ b, HoonMap.get (unpM s'.g) o = some b ∧ b.par = []
  /-- the entries of the halves are at blocks of entries of the need -/
  ent : ∀ q ∈ entries (A 0) hed whole ++ entries (A 0) tel whole, ∃ e ∈ entries (A 0) nex.laz whole, e.o = q.o
  /-- their registers are new or those of the need, none twice -/
  regs : ∀ x ∈ lazyRegs hed ++ lazyRegs tel, x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs nex.laz)
  nodup : (lazyRegs hed ++ lazyRegs tel).Nodup
  /-- (RUN): the new code from the new block under the halves about `x` and `y`, against the old code from the
  target of the `next` under the need about `[x y]`, in one form -/
  run : ∀ {σ : Type} (w : World σ) (x y : Noun) (fh ft : Form) (rs : List Rider),
    WOld w s (nex.laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) →
    RidersApart ((nex.laz, A 0, whole) :: rs) →
    ∃ f', RunS (gul := gul) w s' (jmp0 o) (riders o ((hed, x, fh) :: (tel, y, ft) :: rs)) =
      RunS (gul := gul) w s nex.th (riders nex.th.there ((nex.laz, Noun.cell x y, f') :: rs))

set_option maxHeartbeats 1600000 in
/-- **(SPLIT), the law of `+split`** (Hoon line 6499) for a need with no entry at a soft label: the run of the
new code from the new block under the needs of the halves about `x` and `y` is the run of the old code from the
target of the `next` under the need about `[x y]`. -/
theorem split_law {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hN : NoSoftEnt s nex.laz) (hlax : laxOK nex.laz = true) : SplitPost (gul := gul) s s' nex hed tel o := by
  obtain ⟨rfl, i1, i2, T, M, k1, k2, k3⟩ := splitLS_spl h hok hN
  obtain ⟨g', so, sp⟩ := s'
  have i1' : so = s.soft := i1
  have i2' : sp = s.sofp := i2
  subst i1' i2'
  have M' : Spl (hopS s nex.th).g g' (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T) := M
  clear M h
  obtain ⟨bt, hbt, hpar⟩ := G.th_blk
  have ht : nex.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s nex.th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, G.th_args]) (by simp [finTargets]; exact G.th_soft)
  obtain ⟨lx0, lxe⟩ := laxOK_iff.1 hlax
  -- the splits and the entries of the need
  have hTk : ∀ t ∈ T, ∃ e ∈ nex.laz.ents, e.o = t.o ∧ e.sure = t.sur := fun t ht => by
    have hm : (t.o, t.sur) ∈ entKeys nex.laz.ents := by rw [← k1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    exact ⟨e, he, congrArg Prod.fst hee, congrArg Prod.snd hee⟩
  have hTr : (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).flatMap Spt.regs = lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  have hTo : ∀ t ∈ (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt),
      HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨hok.sofp_none (Nat.le_refl _), hok.soft_none (Nat.le_refl _)⟩
    · obtain ⟨e, he, heo, _⟩ := hTk t ht
      have hno : HoonMap.get s.sofp t.o = none := by rw [← heo]; exact hN e he
      refine ⟨hno, ?_⟩
      rcases G.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) with ⟨_, hs⟩ | hs
      · rw [← heo]; exact hs
      · have hs' : (HoonMap.get s.sofp e.o).isSome = true := hs
        rw [heo, hno] at hs'; cases hs'
  have hlaxT : ∀ t ∈ (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt), laxIn false t.sur.ned = true := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact lx0
    · obtain ⟨e, he, _, hes⟩ := hTk t ht
      rw [← hes]; exact lxe e he
  have hndT : ((⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).flatMap Spt.regs).Nodup := by
    rw [hTr]; exact G.nodup
  obtain ⟨KK, hok', P, hunp, hKK, nN, rN, lN, hrun⟩ := spl_law (gul := gul) _ (s := hopS s nex.th) M' hok1 hlaxT hndT
    (fun x hx => G.regs x (by rw [← hTr]; exact hx)) (fun x hx => G.ncond x (by rw [← hTr]; exact hx)) hTo
    (fun t ht o' c hc => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have h3 := hok.plain_lt (o := o') (c := c) hc
        have h4 := hok.last_lt (o := o') (c := c) hc
        show c.plain ≠ s.g.bo ∧ c.last ≠ s.g.bo
        omega
      · obtain ⟨e, he, heo, _⟩ := hTk t ht
        rw [← heo]
        exact ⟨(G.own.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) o' c hc).2.1.symm, (G.own.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) o' c hc).1.symm⟩)
  have hbo : g'.bo = s.g.bo + 1 := congrArg (fun g : Gen TM => g.bo) P.rest
  have hcd : g'.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
  have htg : g'.tags = s.g.tags := by
    have e := congrArg (fun g : Gen TM => g.tags) P.rest; exact e
  have hre' : s.g.re ≤ g'.re := P.re_le
  have U1 : ∀ x, HoonMap.get (unpM (hopS s nex.th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop nex.th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have frm : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) nex.laz whole, q.o ≠ x) →
      HoonMap.get (unpM g') x = HoonMap.get (unpM s.g) x := fun x hx hno => by
    rw [hunp x, U1, if_neg (Nat.ne_of_lt hx), hKK x (fun t ht e => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have e' : s.g.bo = x := e
        omega
      · obtain ⟨e0, he0, heo, _⟩ := hTk t ht
        exact hno ⟨e0.o, e0.sure, A 0, whole⟩ (List.mem_map.2 ⟨e0, he0, rfl⟩) (heo.trans e))]
    cases HoonMap.get (unpM s.g) x <;> rfl
  have keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ b', HoonMap.get (unpM g') x = some b' ∧ b'.par = b.par := fun x b hb => by
    have hx := unpM_lt hok (by rw [hb]; rfl)
    refine ⟨⟨b.par, KK x ++ b.body, b.fin⟩, ?_, rfl⟩
    rw [hunp x, U1, if_neg (Nat.ne_of_lt hx), hb]; rfl
  -- the registers of the two needs handed back
  have rH := regs_half (fun t => t.sh) hed ⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ T rfl k2
  have rT := regs_half (fun t => t.st) tel ⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ T rfl k3
  have hPerm : (lazyRegs hed ++ lazyRegs tel).Perm
      ((⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).flatMap Spt.nregs) := by
    rw [rH, rT]
    exact perm_flatMap_append _ _ _
  have hregs : ∀ x ∈ lazyRegs hed ++ lazyRegs tel, x < g'.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs nex.laz) := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 (hPerm.mem_iff.1 hx)
    obtain ⟨h1, h2⟩ := rN t ht x hxt
    exact ⟨h1, h2.imp_right (fun h3 => by rw [← hTr]; exact List.mem_flatMap.2 ⟨t, ht, h3⟩)⟩
  -- the requests of the halves at the splits of the entries
  have hEnt : ∀ (sel : Spt → Sure LS) (l : Lazy LS) (v : Noun) (f : Form),
      entKeys l.ents = (T.filter fun t => !sureEmpty (sel t)).map (fun t => (t.o, sel t)) →
      entries v l f = (T.map fun t => (⟨t.o, sel t, v, f⟩ : Req)).filter (fun q => !sureEmpty q.sur) := by
    intro sel l v f k
    rw [entries_keys, k, List.map_map, List.filter_map]
    rfl
  refine ⟨hok', rfl, rfl, rfl, hbo, hre', hcd, htg, frm, keep,
    ⟨_, by show HoonMap.get (unpM g') s.g.bo = _; rw [hunp, U1, if_pos rfl]; rfl, rfl⟩, ?_, hregs,
    hPerm.nodup_iff.2 nN, ?_⟩
  · -- the entries of the halves
    intro q hq
    have hq' : ∃ t ∈ T, t.o = q.o := by
      rcases List.mem_append.1 hq with hq | hq
      · rw [hEnt (fun t => t.sh) hed _ _ k2] at hq
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hq).1
        exact ⟨t, ht, rfl⟩
      · rw [hEnt (fun t => t.st) tel _ _ k3] at hq
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hq).1
        exact ⟨t, ht, rfl⟩
    obtain ⟨t, ht, hto⟩ := hq'
    obtain ⟨e, he, heo, _⟩ := hTk t ht
    exact ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, heo.trans hto⟩
  · -- (RUN)
    intro σ w x y fh ft rs hW hN' hRA
    refine ⟨splitFormL fh ft (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T), ?_⟩
    generalize hFd : splitFormL fh ft (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T) = F
    have hRA' : RidersApart ((nex.laz, Noun.cell x y, F) :: rs) :=
      (ridersApart_iff ((nex.laz, Noun.cell x y, F) :: rs)).2
        ((ridersApart_iff ((nex.laz, A 0, whole) :: rs)).1 hRA)
    have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
    have hE : ∀ q ∈ ridersE ((nex.laz, Noun.cell x y, F) :: rs), q.o < s.g.bo := by
      intro q hq
      rw [ridersE_cons] at hq
      rcases List.mem_append.1 hq with h | h
      · obtain ⟨q', hq', ho, _⟩ := entries_o h
        rw [← ho]; exact EntAt.lt hok (G.ent q' hq')
      · exact hN'.ridersE_lt hok q h
    rw [← hop_law hok nex.th G.th_args ⟨bt, hbt, hpar⟩ w _ hRA' hE bF]
    have hctx : ∀ q ∈ [] ++ riders s.g.bo rs ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned,
        z < s.g.re ∧ z ∉ (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).flatMap Spt.regs := by
      intro q hq z hz
      rw [hTr]
      rw [List.nil_append] at hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨r, hr, hreg⟩ := riders_regs hq
        have hzr := hreg z hz
        exact ⟨(hN' r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 z hzr,
          fun hzl => (List.pairwise_cons.1 hRA).1 r hr z hzl hzr⟩
      · obtain ⟨_, h2⟩ := hW.frames q hq
        obtain ⟨h3, h4⟩ := h2 z hz
        exact ⟨h3, h4 nex.laz (by simp)⟩
    have r := hrun w s.g.bo x y fh ft [] (riders s.g.bo rs) (hok.soft_none (Nat.le_refl _))
      ⟨_, by rw [U1, if_pos rfl], rfl⟩ hctx
    rw [List.nil_append, List.nil_append] at r
    -- no request of a split is at a soft label
    have hlabN : ∀ q ∈ (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).flatMap (Spt.news x y fh ft),
        HoonMap.get s.sofp q.o = none := by
      intro q hq
      obtain ⟨t, ht, hq⟩ := List.mem_flatMap.1 hq
      simp only [Spt.news, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl <;> exact (hTo t ht).1
    have hlabT : ∀ (sel : Spt → Sure LS) (v : Noun) (f : Form),
        ∀ q ∈ (T.map fun t => (⟨t.o, sel t, v, f⟩ : Req)), HoonMap.get s.sofp q.o = none := by
      intro sel v f q hq
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
      exact (hTo t (List.mem_cons_of_mem _ ht)).1
    have hbo_no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
    have nop : ∀ (L : List Req), ∀ q ∈ L, (!sureEmpty q.sur) = false → ∀ m, fillReq m q = some m :=
      fun L q _ hq m => fillReq_empty m q.o q.sur q.v q.f (by simpa using hq)
    -- the side of the halves
    have eL : RunS (gul := gul) w ⟨g', s.soft, s.sofp⟩ (jmp0 s.g.bo) (riders s.g.bo ((hed, x, fh) :: (tel, y, ft) :: rs)) =
        RunS (gul := gul) w ⟨g', s.soft, s.sofp⟩ (jmp0 s.g.bo)
          ((⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).flatMap (Spt.news x y fh ft) ++
            riders s.g.bo rs) := by
      rw [riders_cons, riders_cons, about_eq, about_eq, hEnt (fun t => t.sh) hed x fh k2,
        hEnt (fun t => t.st) tel y ft k3]
      refine RunS_reqEq w _ ?_ ?_
      · have a1 : ReqEq
            (((⟨s.g.bo, hed.sure, x, fh⟩ : Req) ::
                (T.map fun t => (⟨t.o, t.sh, x, fh⟩ : Req)).filter (fun q => !sureEmpty q.sur)) ++
              (((⟨s.g.bo, tel.sure, y, ft⟩ : Req) ::
                (T.map fun t => (⟨t.o, t.st, y, ft⟩ : Req)).filter (fun q => !sureEmpty q.sur)) ++
                riders s.g.bo rs))
            (((⟨s.g.bo, hed.sure, x, fh⟩ : Req) :: (T.map fun t => (⟨t.o, t.sh, x, fh⟩ : Req))) ++
              (((⟨s.g.bo, tel.sure, y, ft⟩ : Req) :: (T.map fun t => (⟨t.o, t.st, y, ft⟩ : Req))) ++
                riders s.g.bo rs)) :=
          ReqEq.append (ReqEq.cons_fill rfl (fun _ => rfl) (reqEq_filter _ _ (nop _)))
            (ReqEq.append (ReqEq.cons_fill rfl (fun _ => rfl) (reqEq_filter _ _ (nop _))) (ReqEq.refl _))
        have a2 : ReqEq
            (((⟨s.g.bo, hed.sure, x, fh⟩ : Req) :: (T.map fun t => (⟨t.o, t.sh, x, fh⟩ : Req))) ++
              ((⟨s.g.bo, tel.sure, y, ft⟩ : Req) :: (T.map fun t => (⟨t.o, t.st, y, ft⟩ : Req))))
            ((⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).flatMap (Spt.news x y fh ft)) :=
          (reqEq_of_perm (perm_news x y fh ft (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T))
            (pairwise_of_nodup (by rw [regsOf_news]; exact nN))).symm
        refine a1.trans ?_
        rw [← List.append_assoc]
        exact ReqEq.append a2 (ReqEq.refl _)
      · show labs s _ = labs s _
        rw [labs_append, labs_append, labs_append,
          labs_nil_of (rq := (⟨s.g.bo, hed.sure, x, fh⟩ : Req) :: _) (fun q hq => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hbo_no
            · exact hlabT _ _ _ q (List.mem_filter.1 hq).1),
          labs_nil_of (rq := (⟨s.g.bo, tel.sure, y, ft⟩ : Req) :: _) (fun q hq => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hbo_no
            · exact hlabT _ _ _ q (List.mem_filter.1 hq).1),
          labs_nil_of hlabN]
        rfl
    -- the side of the need
    have eR : RunS (gul := gul) w (hopS s nex.th) (jmp0 s.g.bo)
          ((⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).map (Spt.old x y fh ft) ++
            riders s.g.bo rs) =
        RunS (gul := gul) w (emitS s ⟨[], [], Termin.hop nex.th⟩) (jmp0 s.g.bo)
          (riders s.g.bo ((nex.laz, Noun.cell x y, F) :: rs)) := by
      rw [riders_cons, about_eq, entries_keys, ← k1, List.map_map]
      refine RunS_reqEq w _ (ReqEq.append ?_ (ReqEq.refl _)) ?_
      · show ReqEq ((⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).map fun t =>
            (⟨t.o, t.sur, Noun.cell x y, splitForm fh ft t.sur.ned⟩ : Req))
          ((⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).map fun t =>
            (⟨t.o, t.sur, Noun.cell x y, F⟩ : Req))
        subst hFd
        exact reqEq_forms _ _ _ _ (splitFormL_in fh ft _ hndT)
      · show labs s _ = labs s _
        rw [labs_append, labs_append,
          labs_nil_of (rq := (⟨s.g.bo, nex.laz.sure, hed.sure, tel.sure⟩ :: T : List Spt).map
            (Spt.old x y fh ft)) (fun q hq => by
            obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
            exact (hTo t ht).1),
          labs_nil_of (rq := (⟨s.g.bo, nex.laz.sure, Noun.cell x y, F⟩ : Req) :: _) (fun q hq => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hbo_no
            · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
              exact (hTo t (List.mem_cons_of_mem _ ht)).1)]
    exact eL.trans (r.trans eR)

/-! ## 7. (JUMPS) of `+split`: the steps put ops in front of blocks and change no terminator

Since 2026-12-17 (Fable), for the clause (JUMPS) of `PostN`.  `FinKeep` is transitive, and the steps of the
model that `+split` and `+into` are made of (`+re`, `+add-ops`, `+must`, `+must-at`, `+split-need`,
`+split-sure`, `+soft-split`) keep it with no premise. -/

/-- Every label has after the step a block with the parameters and the terminator of its block before, or no
block as before.  (Until 2026-12-23: every block after has the terminator of a block before, `FinKeep.fin`; the
parameters and the other direction are for (BLK-SHAPE), run 43: the steps only put ops in front of blocks.) -/
def FinKeep (bl bl' : TM Blob) : Prop :=
  ∀ o, (∀ b, HoonMap.get bl o = some b → ∃ K, HoonMap.get bl' o = some ⟨b.par, K ++ b.body, b.fin⟩) ∧
    (HoonMap.get bl o = none → HoonMap.get bl' o = none)

/-- The text of `FinKeep` until 2026-12-23 (run 44, when it got "ops only in front", for the clause `front` of
`PostN0`): parameters and terminator at every label. -/
theorem FinKeep.pf {bl bl' : TM Blob} (h : FinKeep bl bl') :
    ∀ o, (HoonMap.get bl' o).map (fun b => (b.par, b.fin)) = (HoonMap.get bl o).map (fun b => (b.par, b.fin)) := by
  intro o
  cases hb : HoonMap.get bl o with
  | none => rw [(h o).2 hb]; all_goals rfl
  | some b =>
    obtain ⟨K, hK⟩ := (h o).1 b hb
    rw [hK]; all_goals rfl

theorem FinKeep.refl (bl : TM Blob) : FinKeep bl bl := fun _ => ⟨fun b hb => ⟨[], by rw [hb]; rfl⟩, fun h => h⟩

theorem FinKeep.trans {a b c : TM Blob} (h1 : FinKeep a b) (h2 : FinKeep b c) : FinKeep a c :=
  fun o => ⟨fun b0 hb => by
    obtain ⟨K1, h1'⟩ := (h1 o).1 b0 hb
    obtain ⟨K2, h2'⟩ := (h2 o).1 _ h1'
    exact ⟨K2 ++ K1, by rw [h2', List.append_assoc]⟩, fun hn => (h2 o).2 ((h1 o).2 hn)⟩

/-- **(FRONT) from `FinKeep`**, the proxies the same: in the open code every block keeps its parameters and its
terminator and gets ops only in front. -/
theorem FinKeep.front {s s' : GenSf TM} (h : FinKeep s.g.blocks s'.g.blocks) (hc : s'.g.cond = s.g.cond) :
    ∀ o b, HoonMap.get (unpM s.g) o = some b →
      ∃ K, HoonMap.get (unpM s'.g) o = some ⟨b.par, K ++ b.body, b.fin⟩ := by
  intro o b hb
  rw [get_unpM] at hb ⊢
  cases hr : HoonMap.get s.g.blocks o with
  | none => rw [hr] at hb; cases hb
  | some b0 =>
    rw [hr] at hb
    obtain ⟨K, hK⟩ := (h o).1 b0 hr
    have hb' : renBlob (unproxy s.g.cond) b0 = b := Option.some.inj hb
    subst hb'
    rw [hK, hc]
    exact ⟨K.map (renPole (unproxy s.g.cond)), by simp [renBlob]⟩

/-- Every block after has the terminator of a block before. -/
theorem FinKeep.fin {bl bl' : TM Blob} (h : FinKeep bl bl') :
    ∀ o b', HoonMap.get bl' o = some b' → ∃ b, HoonMap.get bl o = some b ∧ b'.fin = b.fin := by
  intro o b' hb'
  have e := h.pf o
  rw [hb'] at e
  cases hb : HoonMap.get bl o with
  | none => rw [hb] at e; cases e
  | some b =>
    rw [hb] at e
    exact ⟨b, rfl, congrArg Prod.snd (Option.some.inj e)⟩

/-- A state whose blocks have the terminators of blocks of `s`, and whose soft calls are those of `s`, has no
new jump target. -/
theorem NoJmp.finKeep {s s' : GenSf TM} {t : Nat} (h : NoJmp s t) (fk : FinKeep s.g.blocks s'.g.blocks)
    (hso : s'.soft = s.soft) : NoJmp s' t :=
  h.mono (fun x b' hb' => by
      obtain ⟨b, hb, e⟩ := fk.fin x b' hb'
      exact Or.inl ⟨x, b, hb, by rw [e]⟩)
    (fun x c' hc' _ => Or.inl ⟨x, c', by rw [← hso]; exact hc', rfl, rfl⟩)

/-- The steps of `CM` that keep the terminators. -/
def FK {α : Type} (m : CM TM α) : Prop := ∀ g a g', m g = some (a, g') → FinKeep g.blocks g'.blocks

theorem FK.pure {α : Type} (a : α) : FK (pure a : CM TM α) := fun g a' g' h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; exact FinKeep.refl _

theorem FK.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} (hm : FK m) (hf : ∀ a, FK (f a)) :
    FK (m >>= f) := fun g b g' h => by
  obtain ⟨a, g1, e1, e2⟩ := bindC_some h
  exact (hm g a g1 e1).trans (hf a g1 b g' e2)

theorem FK.re : FK (re : CM TM Nat) := fun g a g' h => by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (a, g') := h
  cases h'; exact FinKeep.refl _

theorem FK.addOps (o : Nat) (K : List Pole) : FK (addOps o K : CM TM Unit) := fun g a g' h => by
  unfold Comp.addOps at h
  by_cases hd : g.drop = true
  · rw [if_pos hd] at h
    cases h; exact FinKeep.refl _
  · rw [if_neg hd] at h
    cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      intro x
      refine ⟨fun b0 hb0 => ?_, fun hn => ?_⟩
      · show ∃ K0, HoonMap.get (HoonMap.put g.blocks o { b with body := K ++ b.body }) x = _
        rw [HoonMap.get_put]
        split
        · rename_i e
          rw [e, hb] at hb0
          cases hb0
          exact ⟨K, rfl⟩
        · exact ⟨[], by rw [hb0]; rfl⟩
      · show HoonMap.get (HoonMap.put g.blocks o { b with body := K ++ b.body }) x = none
        rw [HoonMap.get_put]
        split
        · rename_i e
          rw [e, hb] at hn; cases hn
        · exact hn

theorem FK.must (ned : Need) : FK (must ned : CM TM (Nat × Need)) := by
  cases ned with
  | both r h t => exact FK.pure _
  | this r => exact FK.pure _
  | pair p q => exact FK.bind FK.re (fun r => FK.pure _)
  | none => exact FK.bind FK.re (fun r => FK.pure _)
  | lax g r h t =>
    intro g0 a g' h
    have h' : (none : Option ((Nat × Need) × Gen TM)) = some (a, g') := h
    cases h'

theorem FK.mustAt (o : Nat) (ned : Need) : FK (mustAt o ned : CM TM (Nat × Need)) := by
  cases ned with
  | lax g r h t => exact FK.bind FK.re (fun w => FK.bind (FK.addOps _ _) (fun _ => FK.pure _))
  | both r h t => exact FK.must (Need.both r h t)
  | this r => exact FK.must (Need.this r)
  | pair p q => exact FK.must (Need.pair p q)
  | none => exact FK.must Need.none

theorem FK.splitNeed (ned : Need) (o : Nat) : FK (splitNeed ned o : CM TM (Need × Need)) := by
  cases ned with
  | pair p q => exact FK.pure _
  | none => exact FK.pure _
  | this r =>
    exact FK.bind FK.re (fun h => FK.bind FK.re (fun t => FK.bind (FK.addOps _ _) (fun _ => FK.pure _)))
  | both r h t =>
    exact FK.bind (FK.mustAt _ _) (fun hed => FK.bind (FK.mustAt _ _) (fun tel =>
      FK.bind (FK.addOps _ _) (fun _ => FK.pure _)))
  | lax g r h t => exact FK.bind (FK.addOps _ _) (fun _ => FK.pure _)

theorem FK.splitSure (sur : Sure LS) (o : Nat) : FK (splitSure sur o : CM TM (Sure LS × Sure LS)) :=
  fun g a g' h => by
    obtain ⟨_, hn⟩ := splitSure_some (sur := sur) (sh := a.1) (st := a.2) (o := o) (g := g) (g' := g') h
    exact FK.splitNeed _ _ g _ g' hn

/-- A piece at a new label: the blocks are as they were. -/
theorem mkPiece_blocks {j : Nat} {d : Nat × Nat} {way : LazyWay} {sur : Sure LS} {s s1 : GenSf TM}
    {b : List (LazyEnt LS)} (h : (b, s1) = mkPiece j d way sur s) : s1.g.blocks = s.g.blocks := by
  have h1 := (mkPiece_st h).2.1
  rw [h1]

/-- `+soft-split` keeps the terminators. -/
theorem softSplit_fk {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) : FinKeep s.g.blocks s'.g.blocks := by
  obtain ⟨p, sh, st, g1, _, _, hs, s3, e3, e4⟩ := softSplit_eq h
  have f1 := FK.splitSure e.sure p.o s.g (sh, st) g1 hs
  have b3 : s3.g.blocks = g1.blocks := mkPiece_blocks e3
  have b4 : s'.g.blocks = s3.g.blocks := mkPiece_blocks e4
  rw [b4, b3]; exact f1

/-! ## (DEFS) of `+split` (since 2026-12-17, Fable) -/

/-- The ops of `+must-at` define registers of the need, none of the need it gives. -/
theorem MustL.dfs {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hreg : ∀ r ∈ flattenNeed h, r < N) :
    ∀ p ∈ Kh, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed h ∧ d ∉ flattenNeed nh := by
  intro p hp d hd
  cases M with
  | both r h t => cases hp
  | this r => cases hp
  | pair p' q' w hw => cases hp
  | none w hw => cases hp
  | lax g r h t w hw =>
    have hin : d ∈ flattenNeed (Need.lax g r h t) := by
      simp only [laxWholeOps, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | rfl | ⟨x, hx, rfl⟩
      · have e : d = r := by simpa [Opt.aliasDst] using hd.symm
        rw [e]; simp [flattenNeed]
      · have e : d = g := by simpa [Opt.aliasDst] using hd.symm
        rw [e]; simp [flattenNeed]
      · have e : d = x := by simpa [Opt.aliasDst] using hd.symm
        rw [e]
        simp only [flattenNeed, List.mem_cons]
        exact Or.inr (Or.inr hx)
    refine ⟨hin, fun hm => ?_⟩
    have e : d = hr := by simpa [flattenNeed] using hm
    have := hreg d hin
    omega

/-- A register of the need that `+must-at` gives is one of the need or new. -/
theorem MustL.nregs {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh) :
    ∀ z ∈ flattenNeed nh, z ∈ flattenNeed h ∨ N ≤ z := by
  intro z hz
  rcases M.facts.2.2.1 z hz with e | e
  · rw [e]
    rcases M.facts.1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  · exact Or.inl e

/-- **The ops of `+split-need` define registers of the need that is split, and none of the halves.** -/
theorem SplitL.dfs {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K)
    (hnd : (flattenNeed ned).Nodup) (hreg : ∀ r ∈ flattenNeed ned, r < N) :
    ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed ned ∧ d ∉ flattenNeed nh ++ flattenNeed nt := by
  intro p hp d hd
  cases S with
  | pair _ _ => cases hp
  | none => cases hp
  | this r h t hh ht hne =>
    rw [List.mem_singleton.1 hp] at hd
    have e : d = r := by simpa [Opt.aliasDst] using hd.symm
    rw [e]
    have hr := hreg r (by simp [flattenNeed])
    refine ⟨by simp [flattenNeed], fun hm => ?_⟩
    simp only [flattenNeed, List.mem_append, List.mem_singleton] at hm
    omega
  | @both r h t nh' nt' hr tr Kh Kt mh mt hne =>
    have hnd' : (r :: (flattenNeed h ++ flattenNeed t)).Nodup := hnd
    obtain ⟨hr1, hnd2⟩ := List.nodup_cons.1 hnd'
    obtain ⟨_, _, hdis⟩ := List.nodup_append.1 hnd2
    have hrH : ∀ z ∈ flattenNeed h, z < N := fun z hz => hreg z (by simp [flattenNeed, hz])
    have hrT : ∀ z ∈ flattenNeed t, z < N := fun z hz => hreg z (by simp [flattenNeed, hz])
    have hrr : r < N := hreg r (by simp [flattenNeed])
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · have e : d = r := by simpa [Opt.aliasDst] using hd.symm
      rw [e]
      refine ⟨by simp [flattenNeed], fun hm => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · rcases mh.nregs r hm with h1 | h1
        · exact hr1 (List.mem_append_left _ h1)
        · omega
      · rcases mt.nregs r hm with h1 | h1
        · exact hr1 (List.mem_append_right _ h1)
        · omega
    · obtain ⟨h1, h2⟩ := mt.dfs hrT p hp d hd
      refine ⟨by simp [flattenNeed, h1], fun hm => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · rcases mh.nregs d hm with h3 | h3
        · exact hdis d h3 d h1 rfl
        · have := hrT d h1; omega
      · exact h2 hm
    · obtain ⟨h1, h2⟩ := mh.dfs hrH p hp d hd
      refine ⟨by simp [flattenNeed, h1], fun hm => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact h2 hm
      · rcases mt.nregs d hm with h3 | h3
        · exact hdis d h1 d h3 rfl
        · have := hrH d h1; omega
  | lax g r h t =>
    have hnd' : (g :: r :: (flattenNeed nh ++ flattenNeed nt)).Nodup := hnd
    obtain ⟨hg1, hnd2⟩ := List.nodup_cons.1 hnd'
    obtain ⟨hr1, _⟩ := List.nodup_cons.1 hnd2
    simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have e : d = g := by simpa [Opt.aliasDst] using hd.symm
      rw [e]
      exact ⟨by simp [flattenNeed], fun hm => hg1 (List.mem_cons_of_mem _ hm)⟩
    · have e : d = r := by simpa [Opt.aliasDst] using hd.symm
      rw [e]
      exact ⟨by simp [flattenNeed], fun hm => hr1 hm⟩

/-- **(DEFS) of one step of `+split`** at a block: the state after is well formed, and a register that nothing
writes is written by nothing after, when it is no register of the need or is a register of a half. -/
theorem split_step_nodef {s : GenSf TM} {gb : Gen TM} {o : Nat} {sur sh st : Sure LS} (hok : StOK s)
    (hs : splitSure sur o s.g = some ((sh, st), gb))
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < s.g.re)
    (hnc : ∀ x ∈ flattenNeed sur.ned, HoonMap.get s.g.cond x = none)
    (hts : HoonMap.get s.soft o = none)
    (hpo : ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ o ∧ c.last ≠ o) :
    StOK ⟨gb, s.soft, s.sofp⟩ ∧ gb.cond = s.g.cond ∧ gb.bo = s.g.bo ∧ s.g.re ≤ gb.re ∧
    (∀ z ∈ flattenNeed sh.ned ++ flattenNeed st.ned, z ∈ flattenNeed sur.ned ∨ s.g.re ≤ z) ∧
    ∀ x, NoDef s x → (x ∈ flattenNeed sur.ned → x ∈ flattenNeed sh.ned ++ flattenNeed st.ned) →
      NoDef ⟨gb, s.soft, s.sofp⟩ x := by
  obtain ⟨hl, hn⟩ := splitSure_some hs
  obtain ⟨K, S, P0, hndn, hregn, hKr⟩ := splitNeed_specL hn hok.nodrop hnd hlt
  have P : Prep (at1 o K) s.g gb := P0
  have hcK : ∀ x, ∀ p ∈ at1 o K x, p ∈ K := fun x p hp => by
    unfold at1 at hp
    by_cases hx : x = o
    · rw [if_pos hx] at hp; exact hp
    · rw [if_neg hx] at hp; cases hp
  have hunp := unpM_prep P (fun x p hp y hy => by
    rcases S.kregs p (hcK x p hp) y hy with h | h
    · exact hnc y h
    · exact cond_none_of_ge hok h)
  have hok' : StOK ⟨gb, s.soft, s.sofp⟩ := StOK_prep hok P (fun x p hp y hy => hKr p (hcK x p hp) y hy) (NoPl.at1 hts hpo)
  refine ⟨hok', by have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e,
    by have e := congrArg (fun g : Gen TM => g.bo) P.rest; exact e, P.re_le, S.regs, fun x hN hx => ?_⟩
  refine hN.prepU (s' := ⟨gb, s.soft, s.sofp⟩) rfl (at1 o K) hunp (fun o' p hp d hd e => ?_)
  obtain ⟨h1, h2⟩ := S.dfs hnd hlt p (hcK o' p hp) d hd
  rw [e] at h1 h2
  exact h2 (hx h1)

end Formalization.SkaModel.RunSpec
