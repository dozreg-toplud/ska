import lemmas.Total.TermSoft
import lemmas.Run.Model.Ska.MemberSweep

/-! # `+run-shape` returns (track TOT, run twelve, 2026-12-21)

`member` of `+compile-scc-in` at the modes `%must` and `%may` runs `+run-shape` (model `runShape` of
`lemmas/Run/Model/Ska/RunShape.lean`), not `+run`.  Its crash sites are of another kind than those of `+run`: no
block, no register, no tag.  So the return is proved by a DIRECT induction on the nomm with an invariant on the
`laze` alone, not from the case lemmas of `+run` (whose statements are about `gen`).

The invariant `LazeOK n l` of a `laze` at `id-gen` `n`:
* (NORM) and (LOOK0) of the sure need and of every entry (`SureOK`);
* every entry needs something (`+laze-ent-ne` does not crash on it) and its identifier is below `n`;
* the way is a function of the identifier (`WayFn`): two entries with one identifier have one way.  (The
  identifiers themselves may repeat: `+laze-copy` keeps the entry of a soft call apart.)

What a sub-run gives back (`SRet G`): `id-gen` does not fall, the result has `LazeOK`, and an entry of the result
is new (its identifier is at or above `id-gen` before the sub-run) or has the identifier and the way of an entry
of the goal (`Old G n`).  With that the entries that `+laze-copy` unites have one way (`%flat-tag-way` is not
reached).

Every clause was executed first on the 3,104 sub-runs of the 73 logged sweep compiles of the tie table
(`scratch-2026-12-10/track-rn1/total/sweep/Sw1.lean`): 0 false. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## The monad of `+run-shape` -/

/-- The step returns from `st` with `Q`. -/
def SR {α : Type} (m : SM LS α) (st : RSt LS) (Q : α → RSt LS → Prop) : Prop :=
  ∃ a st', m st = some (a, st') ∧ Q a st'

theorem SR.pure {α : Type} {a : α} {st : RSt LS} {Q : α → RSt LS → Prop} (h : Q a st) :
    SR (Pure.pure a : SM LS α) st Q := ⟨a, st, rfl, h⟩

theorem SR.bind {α β : Type} {m : SM LS α} {f : α → SM LS β} {st : RSt LS} {Q : α → RSt LS → Prop}
    {R : β → RSt LS → Prop} (h : SR m st Q) (hf : ∀ a st', Q a st' → SR (f a) st' R) : SR (m >>= f) st R := by
  obtain ⟨a, st', e, q⟩ := h
  obtain ⟨b, st'', e', r⟩ := hf a st' q
  refine ⟨b, st'', ?_, r⟩
  have h' : (m >>= f) st = (m st).bind (fun p => f p.1 p.2) := rfl
  rw [h', e]; exact e'

theorem SR.mono {α : Type} {m : SM LS α} {st : RSt LS} {Q R : α → RSt LS → Prop} (h : SR m st Q)
    (hq : ∀ a st', Q a st' → R a st') : SR m st R := by
  obtain ⟨a, st', e, q⟩ := h
  exact ⟨a, st', e, hq a st' q⟩

theorem SR.lift {α : Type} {o : Option α} {a : α} {st : RSt LS} {Q : α → RSt LS → Prop} (e : o = some a)
    (h : Q a st) : SR (shLiftS o : SM LS α) st Q := ⟨a, st, by rw [e]; rfl, h⟩

theorem SR.id (st : RSt LS) :
    SR (idS : SM LS Nat) st (fun i st' => i = st.idg ∧ st'.idg = st.idg + 1) := ⟨_, _, rfl, rfl, rfl⟩

theorem SR.get (st : RSt LS) : SR (get : SM LS (RSt LS)) st (fun a st' => a = st ∧ st' = st) :=
  ⟨_, _, rfl, rfl, rfl⟩

theorem SR.putSofs (i : Nat) (st : RSt LS) : SR (putSofs i : SM LS Unit) st (fun _ st' => st'.idg = st.idg) :=
  ⟨_, _, rfl, rfl⟩

/-! ## The invariant -/

/-- (NORM) and (LOOK0) of a sure need. -/
def SureOK (s : SureO LS) : Prop := NormO s.ned ∧ 0 ∉ HoonSet.toList s.lok

/-- An entry at `id-gen` `n`: (NORM), (LOOK0), it needs something, its identifier is below `n`. -/
def EntOK (n : Nat) (e : LazeEnt LS) : Prop := SureOK e.sure ∧ sureEmptyO e.sure = false ∧ e.o < n

/-- The entry has the identifier and the way of an entry of `G`. -/
def FromG (G : List (LazeEnt LS)) (e : LazeEnt LS) : Prop := ∃ e0 ∈ G, e0.o = e.o ∧ e0.way = e.way

/-- The way is a function of the identifier. -/
def WayFn (es : List (LazeEnt LS)) : Prop := ∀ e1 ∈ es, ∀ e2 ∈ es, e1.o = e2.o → e1.way = e2.way

/-- **The invariant of a `laze`** at `id-gen` `n`. -/
structure LazeOK (n : Nat) (l : Laze LS) : Prop where
  sure : SureOK l.sure
  ent : ∀ e ∈ l.ents, EntOK n e
  way : WayFn l.ents

/-- The entry is new since `n` or has the identifier and the way of an entry of `G`. -/
def Old (G : List (LazeEnt LS)) (n : Nat) (e : LazeEnt LS) : Prop := n ≤ e.o ∨ FromG G e

theorem sureOK_bunt : SureOK (SureO.bunt : SureO LS) :=
  ⟨by simp [SureO.bunt, NormO], HoonSet.mem_empty 0⟩

theorem EntOK.mono {n m : Nat} {e : LazeEnt LS} (h : EntOK n e) (hnm : n ≤ m) : EntOK m e :=
  ⟨h.1, h.2.1, Nat.lt_of_lt_of_le h.2.2 hnm⟩

theorem LazeOK.mono {n m : Nat} {l : Laze LS} (h : LazeOK n l) (hnm : n ≤ m) : LazeOK m l :=
  ⟨h.sure, fun e he => (h.ent e he).mono hnm, h.way⟩

theorem lazeOK_ned (n : Nat) {ned : NeedOrd} (hn : NormO ned) : LazeOK n (nedL ned : Laze LS) :=
  ⟨⟨hn, HoonSet.mem_empty 0⟩, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩

theorem lazeOK_none (n : Nat) : LazeOK n (noneL : Laze LS) := lazeOK_ned n (by simp [NormO])

theorem lazeOK_this (n : Nat) : LazeOK n (thisL : Laze LS) := lazeOK_ned n (by simp [NormO])

theorem FromG.mem {G : List (LazeEnt LS)} {e : LazeEnt LS} (h : e ∈ G) : FromG G e := ⟨e, h, rfl, rfl⟩

theorem FromG.trans {G H : List (LazeEnt LS)} {e : LazeEnt LS} (h : FromG H e) (hH : ∀ x ∈ H, FromG G x) :
    FromG G e := by
  obtain ⟨x, hx, e1, e2⟩ := h
  obtain ⟨y, hy, e3, e4⟩ := hH x hx
  exact ⟨y, hy, e3.trans e1, e4.trans e2⟩

theorem Old.trans {G H : List (LazeEnt LS)} {n : Nat} {e : LazeEnt LS} (h : FromG H e)
    (hH : ∀ x ∈ H, Old G n x) : Old G n e := by
  obtain ⟨x, hx, e1, e2⟩ := h
  rcases hH x hx with h1 | ⟨y, hy, e3, e4⟩
  · exact Or.inl (e1 ▸ h1)
  · exact Or.inr ⟨y, hy, e3.trans e1, e4.trans e2⟩

theorem wayFn_sub {G es : List (LazeEnt LS)} (hG : WayFn G) (h : ∀ e ∈ es, FromG G e) : WayFn es := by
  intro e1 h1 e2 h2 eo
  obtain ⟨x, hx, a1, a2⟩ := h e1 h1
  obtain ⟨y, hy, b1, b2⟩ := h e2 h2
  rw [← a2, ← b2]
  exact hG x hx y hy (by rw [a1, b1, eo])

theorem mem_entIf {o : Nat} {w : LazeWay} {s : SureO LS} {x : LazeEnt LS} (h : x ∈ lazeEntIf o w s) :
    x = ⟨o, w, s⟩ ∧ sureEmptyO s = false := by
  unfold lazeEntIf at h
  split at h
  · cases h
  · rename_i hne
    rw [List.mem_singleton] at h
    exact ⟨h, by simpa using hne⟩

/-! ## The needs -/

theorem normO_lazeMust : ∀ n : NeedOrd, NormO n → NormO (lazeMust n)
  | NeedOrd.both _ _, hn => hn
  | NeedOrd.this, _ => by simp [lazeMust, NormO]
  | NeedOrd.pair p q, hn => by simp only [lazeMust, NormO] at hn ⊢; exact hn.2
  | NeedOrd.none, _ => by simp [lazeMust, NormO]
  | NeedOrd.lax _ _, _ => by simp [lazeMust, NormO]

theorem normO_splitNed : ∀ n : NeedOrd, NormO n → NormO (splitNed n).1 ∧ NormO (splitNed n).2
  | NeedOrd.both h t, hn => by
    simp only [NormO] at hn
    exact ⟨normO_lazeMust h hn.1, normO_lazeMust t hn.2⟩
  | NeedOrd.this, _ => by simp [splitNed, NormO]
  | NeedOrd.pair p q, hn => by simp only [NormO] at hn; exact ⟨hn.2.1, hn.2.2⟩
  | NeedOrd.none, _ => by simp [splitNed, NormO]
  | NeedOrd.lax h t, hn => by simp only [NormO] at hn; exact ⟨hn.1, hn.2⟩

/-! ## `+laze-split` -/

theorem splitLokS_ret (lok : LS) (h0 : 0 ∉ HoonSet.toList lok) :
    ∃ h t, splitLokS lok = some (h, t) ∧ 0 ∉ HoonSet.toList (h : LS) ∧ 0 ∉ HoonSet.toList (t : LS) := by
  unfold splitLokS
  generalize hacc : ((HoonSet.empty, HoonSet.empty) : LS × LS) = acc
  have ha : 0 ∉ HoonSet.toList acc.1 ∧ 0 ∉ HoonSet.toList acc.2 := by
    subst hacc; exact ⟨HoonSet.mem_empty 0, HoonSet.mem_empty 0⟩
  clear hacc
  generalize HoonSet.toList lok = l at h0
  induction l generalizing acc with
  | nil => exact ⟨acc.1, acc.2, rfl, ha⟩
  | cons x r ih =>
    have hx : x ≠ 0 := fun e => h0 (e ▸ List.mem_cons_self)
    have hr : 0 ∉ r := fun e => h0 (List.mem_cons_of_mem _ e)
    obtain ⟨h, t⟩ := acc
    rw [List.foldl_cons]
    simp only [Option.bind_some, if_neg hx]
    split
    · exact ih _ ha hr
    · rename_i h13
      have hm : mas x ≠ 0 := by
        have := mas_ge2 (a := x) (by omega)
        omega
      split
      · exact ih _ ⟨(by rw [HoonSet.mem_put]; rintro (e | e); exact hm e.symm; exact ha.1 e), ha.2⟩ hr
      · exact ih _ ⟨ha.1, (by rw [HoonSet.mem_put]; rintro (e | e); exact hm e.symm; exact ha.2 e)⟩ hr

theorem lazeSplitSure_ret {s : SureO LS} (h : SureOK s) :
    ∃ a b, lazeSplitSure s = some (a, b) ∧ SureOK a ∧ SureOK b := by
  obtain ⟨lh, lt, e, h1, h2⟩ := splitLokS_ret s.lok h.2
  have hn := normO_splitNed s.ned h.1
  exact ⟨_, _, by unfold lazeSplitSure; rw [e]; rfl, ⟨hn.1, h1⟩, ⟨hn.2, h2⟩⟩

/-- The pieces of the entries in `+laze-split` and `+laze-into`: each piece is an entry of the first. -/
theorem halves_ret {n : Nat} (f : SureO LS → Option (SureO LS × SureO LS))
    (hf : ∀ s, SureOK s → ∃ a b, f s = some (a, b) ∧ SureOK a ∧ SureOK b) {ents : List (LazeEnt LS)}
    (he : ∀ e ∈ ents, EntOK n e) :
    ∃ hs, ents.mapM (fun e => (f e.sure).map fun (eh, et) =>
        (lazeEntIf e.o e.way eh, lazeEntIf e.o e.way et)) = some hs ∧
      (∀ e ∈ (hs.map Prod.fst).flatten, EntOK n e ∧ FromG ents e) ∧
      (∀ e ∈ (hs.map Prod.snd).flatten, EntOK n e ∧ FromG ents e) := by
  obtain ⟨hs, ehs, q⟩ := mapM_some (fun e : LazeEnt LS => (f e.sure).map fun (eh, et) =>
      (lazeEntIf e.o e.way eh, lazeEntIf e.o e.way et))
    (fun y => (∀ x ∈ y.1, EntOK n x ∧ FromG ents x) ∧ (∀ x ∈ y.2, EntOK n x ∧ FromG ents x)) ents
    (fun e hin => by
      obtain ⟨a, b, ee, qa, qb⟩ := hf e.sure (he e hin).1
      refine ⟨_, by rw [ee]; rfl, ?_, ?_⟩
      · intro x hx
        obtain ⟨rfl, hne⟩ := mem_entIf hx
        exact ⟨⟨qa, hne, (he e hin).2.2⟩, e, hin, rfl, rfl⟩
      · intro x hx
        obtain ⟨rfl, hne⟩ := mem_entIf hx
        exact ⟨⟨qb, hne, (he e hin).2.2⟩, e, hin, rfl, rfl⟩)
  refine ⟨hs, ehs, ?_, ?_⟩
  · intro e hin
    obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 hin
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (q y hy).1 e hel
  · intro e hin
    obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 hin
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (q y hy).2 e hel

/-- **`+laze-split` returns** with two lazes of the invariant whose entries are entries of the first. -/
theorem lazeSplit_ret {n : Nat} {laz : Laze LS} (h : LazeOK n laz) :
    ∃ a b, lazeSplit laz = some (a, b) ∧ LazeOK n a ∧ LazeOK n b ∧ (∀ e ∈ a.ents, FromG laz.ents e) ∧
      (∀ e ∈ b.ents, FromG laz.ents e) := by
  obtain ⟨sa, sb, es, ha, hb⟩ := lazeSplitSure_ret h.sure
  unfold lazeSplit
  rw [es]
  simp only [Option.bind_some]
  by_cases hemp : laz.ents.isEmpty = true
  · rw [if_pos hemp]
    exact ⟨_, _, rfl, ⟨ha, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩,
      ⟨hb, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩
  · rw [if_neg hemp]
    obtain ⟨hs, ehs, q1, q2⟩ := halves_ret lazeSplitSure (fun s hs => lazeSplitSure_ret hs) h.ent
    refine ⟨_, _, by rw [ehs]; rfl, ⟨ha, fun e he => (q1 e he).1, wayFn_sub h.way fun e he => (q1 e he).2⟩,
      ⟨hb, fun e he => (q2 e he).1, wayFn_sub h.way fun e he => (q2 e he).2⟩, fun e he => (q1 e he).2,
      fun e he => (q2 e he).2⟩

end Formalization.SkaModel.Total
