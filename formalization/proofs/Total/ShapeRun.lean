import proofs.Total.TermSoft
import proofs.Model.Ska.MemberSweep
import proofs.Total.SweepEnds

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+run-shape` returns

`member` of `+compile-scc-in` at the modes `%must` and `%may` runs `+run-shape` (model `runShape` of
`proofs/Model/Ska/RunShape.lean`), not `+run`.  Its crash sites are of another kind than those of `+run`: no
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
reached). -/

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

theorem SR.get (st : RSt LS) : SR (get : SM LS (RSt LS)) st (fun a st' => st = a ∧ st = st') :=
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

theorem retsOrd_ne_none : ∀ r : Rets, retsOrd r ≠ NeedOrd.none
  | Rets.one => by simp [retsOrd]
  | Rets.pair _ _ => by simp [retsOrd]

/-- `(rets-ord mine.gen)` is a normal need: it has no `%none`. -/
theorem normO_retsOrd : ∀ r : Rets, NormO (retsOrd r)
  | Rets.one => by simp [retsOrd, NormO]
  | Rets.pair p q => by
    show ¬(retsOrd p = NeedOrd.none ∧ retsOrd q = NeedOrd.none) ∧ NormO (retsOrd p) ∧ NormO (retsOrd q)
    exact ⟨fun h => retsOrd_ne_none p h.1, normO_retsOrd p, normO_retsOrd q⟩

/-- The goal `done` of a function that returns in the shape `mi` has the invariant. -/
theorem lazeOK_done (n : Nat) (mi : Rets) : LazeOK n (doneL mi : Laze LS) := lazeOK_ned n (normO_retsOrd mi)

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
  rw [← mem_looks] at h0
  generalize looks lok = l at h0
  induction l generalizing acc with
  | nil => exact ⟨acc.1, acc.2, rfl, ha⟩
  | cons x r ih =>
    have hx : x ≠ 0 := fun e => h0 (e ▸ List.mem_cons_self)
    have hr : 0 ∉ r := fun e => h0 (List.mem_cons_of_mem _ e)
    obtain ⟨h, t⟩ := acc
    rw [List.foldl_cons]
    simp only [Option.bind_some, ite_eq_right hx]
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
  · rw [ite_eq_left hemp]
    exact ⟨_, _, rfl, ⟨ha, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩,
      ⟨hb, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩
  · rw [ite_eq_right hemp]
    obtain ⟨hs, ehs, q1, q2⟩ := halves_ret lazeSplitSure (fun s hs => lazeSplitSure_ret hs) h.ent
    refine ⟨_, _, by rw [ehs]; rfl, ⟨ha, fun e he => (q1 e he).1, wayFn_sub h.way fun e he => (q1 e he).2⟩,
      ⟨hb, fun e he => (q2 e he).1, wayFn_sub h.way fun e he => (q2 e he).2⟩, fun e he => (q1 e he).2,
      fun e he => (q2 e he).2⟩

/-! ## `+laze-into` -/

theorem mas_ne0 {a : Nat} (h : 2 ≤ a) : mas a ≠ 0 := by
  by_cases h4 : 4 ≤ a
  · have := mas_ge2 h4; omega
  · have : a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl <;> simp [mas]

theorem gep_some_ne {a b u : Nat} (h : gep a b = some (some u)) : u ≠ 0 := by
  unfold gep at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · have e := Option.some.inj (Option.some.inj h); omega
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  have e := Option.some.inj (Option.some.inj h)
  have h1 : 2 ^ (Hoon.metF 0 b - Hoon.metF 0 a) ≤
      (b &&& (2 ^ (Hoon.metF 0 b - Hoon.metF 0 a) - 1)) ||| 2 ^ (Hoon.metF 0 b - Hoon.metF 0 a) := Nat.right_le_or
  have h2 : 0 < 2 ^ (Hoon.metF 0 b - Hoon.metF 0 a) := Nat.two_pow_pos _
  rw [← e]
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 h1)

theorem intoLokS_ret {axe : Nat} (ha : axe ≠ 0) (lok : LS) (h0 : 0 ∉ HoonSet.toList lok) :
    ∃ d r, intoLokS axe lok = some (d, r) ∧ 0 ∉ HoonSet.toList (d : LS) ∧ 0 ∉ HoonSet.toList (r : LS) := by
  unfold intoLokS
  generalize hacc : ((HoonSet.empty, HoonSet.empty) : LS × LS) = acc
  have hk : 0 ∉ HoonSet.toList acc.1 ∧ 0 ∉ HoonSet.toList acc.2 := by
    subst hacc; exact ⟨HoonSet.mem_empty 0, HoonSet.mem_empty 0⟩
  clear hacc
  rw [← mem_looks] at h0
  generalize looks lok = l at h0
  induction l generalizing acc with
  | nil =>
    obtain ⟨d, r⟩ := acc
    refine ⟨_, _, rfl, hk.1, ?_⟩
    split
    · exact hk.2
    · rw [HoonSet.mem_put]; rintro (e | e)
      · exact ha e.symm
      · exact hk.2 e
  | cons x r ih =>
    have hx : x ≠ 0 := fun e => h0 (e ▸ List.mem_cons_self)
    have hr : 0 ∉ r := fun e => h0 (List.mem_cons_of_mem _ e)
    obtain ⟨d, rr⟩ := acc
    rw [List.foldl_cons]
    cases hg : gep axe x with
    | none => have := gep_isSome ha hx; rw [hg] at this; cases this
    | some rest =>
      simp only [Option.bind_some, hg, Option.map_some]
      cases rest with
      | none =>
        exact ih _ ⟨hk.1, (by rw [HoonSet.mem_put]; rintro (e | e); exact hx e.symm; exact hk.2 e)⟩ hr
      | some u =>
        have hu := gep_some_ne hg
        by_cases hu1 : u = 1
        · simp only [ite_eq_left hu1]; exact ih _ hk hr
        · simp only [ite_eq_right hu1]
          exact ih _ ⟨(by rw [HoonSet.mem_put]; rintro (e | e); exact hu e.symm; exact hk.1 e), hk.2⟩ hr

theorem foldTack_norm : ∀ (tack : List (Bool × NeedOrd)) (acc : NeedOrd), NormO acc → (∀ e ∈ tack, NormO e.2) →
    NormO (tack.foldl (fun acc (e : Bool × NeedOrd) => if e.1 then consOrd acc e.2 else consOrd e.2 acc) acc)
  | [], acc, ha, _ => ha
  | e :: r, acc, ha, ht => by
    rw [List.foldl_cons]
    refine foldTack_norm r _ ?_ (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    have he := ht e List.mem_cons_self
    split
    · exact normO_consOrd ha he
    · exact normO_consOrd he ha

theorem tackOK {b : Bool} {x : NeedOrd} {tack : List (Bool × NeedOrd)} (hx : NormO x)
    (ht : ∀ e ∈ tack, NormO e.2) : ∀ e ∈ (b, x) :: tack, NormO e.2 := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact hx
  · exact ht e he

theorem intoGo_ret : ∀ (axe : Nat) (ned : NeedOrd) (tack : List (Bool × NeedOrd)), axe ≠ 0 → NormO ned →
    (∀ e ∈ tack, NormO e.2) → ∃ d r, intoGo axe ned tack = some (d, r) ∧ NormO d ∧ NormO r := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned tack ha hn ht
    rw [intoGo.eq_def]
    by_cases h1 : axe = 1
    · rw [ite_eq_left h1]; exact ⟨_, _, rfl, hn, foldTack_norm tack _ (by simp [NormO]) ht⟩
    · rw [ite_eq_right h1, ite_eq_right ha]
      have hlt : mas axe < axe := mas_lt axe (by omega)
      have hm : mas axe ≠ 0 := mas_ne0 (by omega)
      cases ned with
      | none => exact ih _ hlt _ _ hm hn (tackOK hn ht)
      | this => exact ih _ hlt _ _ hm hn (tackOK hn ht)
      | pair p q =>
        simp only [NormO] at hn
        dsimp only
        split
        · exact ih _ hlt _ _ hm hn.2.1 (tackOK hn.2.2 ht)
        · exact ih _ hlt _ _ hm hn.2.2 (tackOK hn.2.1 ht)
      | lax p q =>
        simp only [NormO] at hn
        dsimp only
        split
        · exact ih _ hlt _ _ hm hn.1 (tackOK hn.2 ht)
        · exact ih _ hlt _ _ hm hn.2 (tackOK hn.1 ht)
      | both p q =>
        simp only [NormO] at hn
        dsimp only
        split
        · exact ih _ hlt _ _ hm (normO_lazeMust _ hn.1) (tackOK (normO_lazeMust _ hn.2) ht)
        · exact ih _ hlt _ _ hm (normO_lazeMust _ hn.2) (tackOK (normO_lazeMust _ hn.1) ht)

theorem lazeIntoSure_ret {axe : Nat} (ha : axe ≠ 0) {s : SureO LS} (h : SureOK s) :
    ∃ a b, lazeIntoSure axe s = some (a, b) ∧ SureOK a ∧ SureOK b := by
  obtain ⟨ld, lr, el, h1, h2⟩ := intoLokS_ret ha s.lok h.2
  have hn : ∃ d r, intoNed axe s.ned = some (d, r) ∧ NormO d ∧ NormO r := by
    unfold intoNed
    split
    · exact ⟨_, _, rfl, h.1, by simp [NormO]⟩
    · exact intoGo_ret axe s.ned [] ha h.1 (fun _ he => nomatch he)
  obtain ⟨nd, nr, en, h3, h4⟩ := hn
  exact ⟨_, _, by unfold lazeIntoSure; rw [ite_eq_right ha, el]; simp only [Option.bind_some, en]; rfl, ⟨h3, h1⟩,
    ⟨h4, h2⟩⟩

/-- **`+laze-into` returns** at an axis that is not 0. -/
theorem lazeInto_ret {n axe : Nat} (hax : axe ≠ 0) {laz : Laze LS} (h : LazeOK n laz) :
    ∃ a b, lazeInto axe laz = some (a, b) ∧ LazeOK n a ∧ LazeOK n b ∧ (∀ e ∈ a.ents, FromG laz.ents e) ∧
      (∀ e ∈ b.ents, FromG laz.ents e) := by
  obtain ⟨sa, sb, es, ha, hb⟩ := lazeIntoSure_ret hax h.sure
  unfold lazeInto
  rw [es]
  simp only [Option.bind_some]
  by_cases hemp : laz.ents.isEmpty = true
  · rw [ite_eq_left hemp]
    exact ⟨_, _, rfl, ⟨ha, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩,
      ⟨hb, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩
  · rw [ite_eq_right hemp]
    obtain ⟨hs, ehs, q1, q2⟩ := halves_ret (lazeIntoSure axe) (fun s hs => lazeIntoSure_ret hax hs) h.ent
    refine ⟨_, _, by rw [ehs]; rfl, ⟨ha, fun e he => (q1 e he).1, wayFn_sub h.way fun e he => (q1 e he).2⟩,
      ⟨hb, fun e he => (q2 e he).1, wayFn_sub h.way fun e he => (q2 e he).2⟩, fun e he => (q1 e he).2,
      fun e he => (q2 e he).2⟩

/-! ## `+laze-from` -/

theorem fromOrd_ret : ∀ (axe : Nat) (ned : NeedOrd), axe ≠ 0 → NormO ned → ned ≠ NeedOrd.none →
    ∃ n, fromOrd axe ned = some n ∧ NormO n ∧ n ≠ NeedOrd.none := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned ha hn hne
    rw [fromOrd]
    by_cases h1 : axe = 1
    · rw [ite_eq_left h1]; exact ⟨_, rfl, hn, hne⟩
    · rw [ite_eq_right h1, ite_eq_right ha]
      obtain ⟨x, ex, nx, xne⟩ := ih _ (mas_lt axe (by omega)) ned (mas_ne0 (by omega)) hn hne
      split
      · exact ⟨_, by rw [ex]; rfl, by simp only [NormO]; exact ⟨fun h => xne h.1, nx, trivial⟩, by simp⟩
      · exact ⟨_, by rw [ex]; rfl, by simp only [NormO]; exact ⟨fun h => xne h.2, trivial, nx⟩, by simp⟩

theorem fromSureS_ret {ax : Nat} (hax : 2 ≤ ax) {s : SureO LS} (h : SureOK s) :
    ∃ s', fromSureS ax s = some s' ∧ SureOK s' ∧ sureEmptyO s' = false := by
  unfold fromSureS
  rw [ite_eq_right (by omega), ite_eq_right (show ¬ 0 ∈ HoonSet.toList s.lok from h.2)]
  by_cases hn : s.ned = NeedOrd.none
  · rw [ite_eq_left hn, ite_eq_right (by omega)]
    refine ⟨_, rfl, ⟨by simp [NormO], ?_⟩, ?_⟩
    · dsimp only
      split
      · rw [zmem_setOne]; omega
      · intro h0; have := setRun_ge hax h.2 0 h0; omega
    · rw [Bool.eq_false_iff]
      intro hs
      simp only [sureEmptyO, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hs2 := (HoonSet.small_iff _).1 hs.2
      split at hs2
      · have := hs2 ax ((zmem_setOne ax ax).2 rfl); omega
      · rename_i hemp
        have hne : HoonSet.toList s.lok ≠ [] := fun e => hemp ((HoonSet.isEmpty_iff _).2 e)
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        have h1 := hs2 _ ((zmem_setRun _ _ _).2 ⟨x, hx, rfl⟩)
        have h2 := setRun_ge hax h.2 _ ((zmem_setRun _ _ _).2 ⟨x, hx, rfl⟩)
        omega
  · rw [ite_eq_right hn]
    obtain ⟨n, en, nn, nne⟩ := fromOrd_ret ax s.ned (by omega) h.1 hn
    refine ⟨_, by rw [en]; rfl, ⟨nn, fun h0 => by have := setRun_ge hax h.2 0 h0; omega⟩, ?_⟩
    simp [sureEmptyO, nne]

/-- **`+laze-from` returns** at an axis above 1 (`%flat-ne` is not reached). -/
theorem lazeFrom_ret {n ax : Nat} (hax : 2 ≤ ax) {laz : Laze LS} (h : LazeOK n laz) :
    ∃ l, lazeFrom ax laz = some l ∧ LazeOK n l ∧ ∀ e ∈ l.ents, FromG laz.ents e := by
  obtain ⟨sur, es, hs, -⟩ := fromSureS_ret hax h.sure
  obtain ⟨ents, ee, q⟩ := mapM_some
    (fun e : LazeEnt LS => (fromSureS ax e.sure).bind fun es => lazeEntNe { e with sure := es })
    (fun y => EntOK n y ∧ FromG laz.ents y) laz.ents (fun e he => by
      obtain ⟨s', e1, h1, h2⟩ := fromSureS_ret hax (h.ent e he).1
      exact ⟨⟨e.o, e.way, s'⟩, by rw [e1]; simp [lazeEntNe, h2], ⟨h1, h2, (h.ent e he).2.2⟩, e, he, rfl, rfl⟩)
  exact ⟨⟨sur, ents⟩, by unfold lazeFrom; rw [es]; simp only [Option.bind_some, ee]; rfl,
    ⟨hs, fun e he => (q e he).1, wayFn_sub h.way fun e he => (q e he).2⟩, fun e he => (q e he).2⟩

/-! ## `+laze-copy` -/

/-- Entries of the two lists with one identifier have one way. -/
def Compat (A B : List (LazeEnt LS)) : Prop := ∀ e1 ∈ A, ∀ e2 ∈ B, e1.o = e2.o → e1.way = e2.way

theorem wayFn_append {A B : List (LazeEnt LS)} (hA : WayFn A) (hB : WayFn B) (hc : Compat A B) :
    WayFn (A ++ B) := by
  intro e1 h1 e2 h2 eo
  rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
  · exact hA e1 h1 e2 h2 eo
  · exact hc e1 h1 e2 h2 eo
  · exact (hc e2 h2 e1 h1 eo.symm).symm
  · exact hB e1 h1 e2 h2 eo

theorem uniOrd_ne_none {a b : NeedOrd} (ha : NormO a) (hb : NormO b) (hne : a ≠ NeedOrd.none) :
    uniOrd a b ≠ NeedOrd.none := by
  intro e
  have h := (leO_uni a b ha hb).1.1
  rw [e] at h
  cases a <;> first | exact hne rfl | simp [LeO] at h

theorem uniSure_ok {a b : SureO LS} (ha : SureOK a) (hb : SureOK b) :
    SureOK (⟨uniOrd a.ned b.ned, HoonSet.uni a.lok b.lok⟩ : SureO LS) :=
  ⟨normO_uni ha.1 hb.1, by
    show 0 ∉ HoonSet.toList (HoonSet.uni a.lok b.lok)
    rw [HoonSet.mem_uni]; rintro (h | h)
    · exact ha.2 h
    · exact hb.2 h⟩

theorem uniSure_ne {a b : SureO LS} (ha : SureOK a) (hb : SureOK b) (hne : sureEmptyO a = false) :
    sureEmptyO (⟨uniOrd a.ned b.ned, HoonSet.uni a.lok b.lok⟩ : SureO LS) = false := by
  rw [Bool.eq_false_iff] at hne ⊢
  intro h
  apply hne
  simp only [sureEmptyO, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨Classical.byContradiction fun hx => uniOrd_ne_none ha.1 hb.1 hx h1, ?_⟩
  rw [HoonSet.small_iff] at h2 ⊢
  exact fun x hx => h2 x ((HoonSet.mem_uni _ _ _).2 (Or.inl hx))

theorem mem_of_getLast {α : Type} : ∀ (l : List α) (a : α), l.getLast? = some a → a ∈ l
  | [], a, h => by simp at h
  | [x], a, h => by simp at h; simp [h]
  | x :: y :: r, a, h => by
    rw [List.getLast?_cons_cons] at h
    exact List.mem_cons_of_mem _ (mem_of_getLast (y :: r) a h)

theorem lazeMergeEnt_ret {n : Nat} (sofs : LS) {sec : List (LazeEnt LS)} {e : LazeEnt LS} (he : EntOK n e)
    (hsec : ∀ m ∈ sec, EntOK n m) (hc : ∀ m ∈ sec, e.o = m.o → e.way = m.way) :
    ∃ e', lazeMergeEnt sofs sec e = some e' ∧ EntOK n e' ∧ e'.o = e.o ∧ e'.way = e.way := by
  unfold lazeMergeEnt
  split
  · exact ⟨e, rfl, he, rfl, rfl⟩
  · cases hl : lastE sec e.o with
    | none => exact ⟨e, rfl, he, rfl, rfl⟩
    | some m =>
      have hm := List.mem_filter.1 (mem_of_getLast _ _ hl)
      have hmo : m.o = e.o := by simpa using hm.2
      have hw : e.way = m.way := hc m hm.1 hmo.symm
      have hne := uniSure_ne he.1 (hsec m hm.1).1 he.2.1
      refine ⟨⟨e.o, e.way, ⟨uniOrd e.sure.ned m.sure.ned, HoonSet.uni e.sure.lok m.sure.lok⟩⟩, ?_,
        ⟨uniSure_ok he.1 (hsec m hm.1).1, hne, he.2.2⟩, rfl, rfl⟩
      simp [hw, lazeEntNe, hne]

/-- **`+laze-copy` returns** on two lazes whose entries with one identifier have one way (`%flat-tag-way` and
`%flat-ne` are not reached); an entry of the result has the identifier and the way of an entry of one of them. -/
theorem lazeCopy_ret {n : Nat} (sofs : LS) {a b : Laze LS} (ha : LazeOK n a) (hb : LazeOK n b)
    (hc : Compat a.ents b.ents) :
    ∃ l, lazeCopy sofs a b = some l ∧ LazeOK n l ∧ ∀ e ∈ l.ents, FromG (a.ents ++ b.ents) e := by
  have hsur := uniSure_ok ha.sure hb.sure
  have hw : WayFn (a.ents ++ b.ents) := wayFn_append ha.way hb.way hc
  unfold lazeCopy
  dsimp only
  by_cases h2 : b.ents.isEmpty = true
  · rw [ite_eq_left h2]
    exact ⟨_, rfl, ⟨hsur, ha.ent, ha.way⟩, fun e he => FromG.mem (List.mem_append_left _ he)⟩
  · rw [ite_eq_right h2]
    by_cases h1 : a.ents.isEmpty = true
    · rw [ite_eq_left h1]
      exact ⟨_, rfl, ⟨hsur, hb.ent, hb.way⟩, fun e he => FromG.mem (List.mem_append_right _ he)⟩
    · rw [ite_eq_right h1]
      obtain ⟨ms, ems, q⟩ := mapM_some (lazeMergeEnt sofs b.ents) (fun y => EntOK n y ∧ FromG a.ents y) a.ents
        (fun e he => by
          obtain ⟨e', ee, q1, q2, q3⟩ := lazeMergeEnt_ret sofs (ha.ent e he) hb.ent (fun m hm => hc e he m hm)
          exact ⟨e', ee, q1, e, he, q2.symm, q3.symm⟩)
      rw [ems]
      refine ⟨_, rfl, ?_⟩
      have hsub : ∀ e ∈ ms ++ b.ents.filter (fun e =>
          !((a.ents.any fun x => x.o == e.o) && !sofsHas sofs e.o)), EntOK n e ∧ FromG (a.ents ++ b.ents) e := by
        intro e he
        rcases List.mem_append.1 he with he | he
        · obtain ⟨x, hx, e1, e2⟩ := (q e he).2
          exact ⟨(q e he).1, x, List.mem_append_left _ hx, e1, e2⟩
        · have hin := (List.mem_filter.1 he).1
          exact ⟨hb.ent e hin, FromG.mem (List.mem_append_right _ hin)⟩
      exact ⟨⟨hsur, fun e he => (hsub e he).1, wayFn_sub hw fun e he => (hsub e he).2⟩, fun e he => (hsub e he).2⟩

theorem lazeCopyM_ret {a b : Laze LS} {st : RSt LS} (ha : LazeOK st.idg a) (hb : LazeOK st.idg b)
    (hc : Compat a.ents b.ents) :
    SR (lazeCopyM a b) st (fun l st' => st = st' ∧ LazeOK st.idg l ∧ ∀ e ∈ l.ents, FromG (a.ents ++ b.ents) e) := by
  obtain ⟨l, e, q1, q2⟩ := lazeCopy_ret st.sofs ha hb hc
  have h' : lazeCopyM a b st = (lazeCopy st.sofs a b).map (·, st) := rfl
  exact ⟨l, st, by rw [h', e]; rfl, rfl, q1, q2⟩

/-! ## The arms that take identifiers -/

theorem lazeOK_cons {n i : Nat} {s : SureO LS} {w : LazeWay} {es : List (LazeEnt LS)} (hs : SureOK s)
    (hne : sureEmptyO s = false) (hi : i < n) (hes : ∀ e ∈ es, EntOK i e) (hw : WayFn es) :
    LazeOK n (⟨SureO.bunt, ⟨i, w, s⟩ :: es⟩ : Laze LS) := by
  refine ⟨sureOK_bunt, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨hs, hne, hi⟩
    · exact (hes e he).mono (Nat.le_of_lt hi)
  · intro e1 h1 e2 h2 eo
    rcases List.mem_cons.1 h1 with rfl | h1 <;> rcases List.mem_cons.1 h2 with rfl | h2
    · rfl
    · have := (hes e2 h2).2.2; exact absurd eo (by show i ≠ e2.o; omega)
    · have := (hes e1 h1).2.2; exact absurd eo (by show e1.o ≠ i; omega)
    · exact hw e1 h1 e2 h2 eo

/-- **`+laze-bound`** at a new identifier. -/
theorem lazeBound_ok {i : Nat} {lf : Laze LS} (h : LazeOK i lf) :
    LazeOK (i + 1) (lazeBound i lf) ∧ ∀ e ∈ (lazeBound i lf).ents, e.o = i ∨ e ∈ lf.ents := by
  unfold lazeBound lazeEntIf
  by_cases hs : sureEmptyO lf.sure = true
  · rw [ite_eq_left hs]
    exact ⟨⟨sureOK_bunt, fun e he => (h.ent e he).mono (Nat.le_succ i), h.way⟩, fun e he => Or.inr he⟩
  · rw [ite_eq_right hs]
    refine ⟨lazeOK_cons h.sure (by simpa using hs) (Nat.lt_succ_self i) h.ent h.way, ?_⟩
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inl rfl
    · exact Or.inr he

/-- **`+laze-past` returns** where `+hinted` does. -/
theorem lazePast_ret {env : ShapeEnv} {laz : Laze LS} {nom : Nomm} {st : RSt LS} (h : LazeOK st.idg laz)
    (hh : ∃ b, hinted env.pure nom = some b) :
    SR (lazePast env laz nom) st (fun l st' => st.idg ≤ st'.idg ∧ LazeOK st'.idg l ∧
      ∀ e ∈ l.ents, st.idg ≤ e.o ∨ e ∈ laz.ents) := by
  unfold lazePast
  by_cases hs : sureEmptyO laz.sure = true
  · rw [ite_eq_left hs]; exact SR.pure ⟨Nat.le_refl _, h, fun e he => Or.inr he⟩
  · rw [ite_eq_right hs]
    obtain ⟨b, eb⟩ := hh
    refine SR.bind (SR.lift eb (Q := fun a st' => b = a ∧ st = st') ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    cases b with
    | false => exact SR.pure ⟨Nat.le_refl _, h, fun e he => Or.inr he⟩
    | true =>
      refine SR.bind (SR.id st) ?_
      rintro i st1 ⟨rfl, e1⟩
      refine SR.pure ⟨by omega, ?_, ?_⟩
      · exact lazeOK_cons h.sure (by simpa using hs) (by omega) h.ent h.way
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact Or.inl (Nat.le_refl _)
        · exact Or.inr he

theorem soundS_none (env : ShapeEnv) (nom : Nomm) : soundS env nom NeedOrd.none = some true := by
  unfold soundS soundFar
  cases nom <;> rfl

/-- **`+laze-past-if` returns** where `+sound` does (`%flat-ne` is not reached: `+sound` holds of a need
`%none`). -/
theorem lazePastIf_ret {env : ShapeEnv} {laz : Laze LS} {nom : Nomm} {st : RSt LS} (h : LazeOK st.idg laz)
    (hh : ∀ ned, ∃ b, soundS env nom ned = some b) :
    SR (lazePastIf env laz nom) st (fun l st' => st.idg ≤ st'.idg ∧ LazeOK st'.idg l ∧
      ∀ e ∈ l.ents, st.idg ≤ e.o ∨ e ∈ laz.ents) := by
  unfold lazePastIf
  have hk : SR (if HoonSet.small laz.sure.lok then shLiftS (soundS env nom laz.sure.ned) else Pure.pure false :
      SM LS Bool) st (fun keep st' => st = st' ∧ (keep = false → sureEmptyO laz.sure = false)) := by
    by_cases hs : HoonSet.small laz.sure.lok = true
    · rw [ite_eq_left hs]
      obtain ⟨b, eb⟩ := hh laz.sure.ned
      refine SR.lift eb ⟨rfl, fun hb => ?_⟩
      subst hb
      have hne : laz.sure.ned ≠ NeedOrd.none := fun e => by
        rw [e, soundS_none] at eb; cases eb
      simp [sureEmptyO, hne]
    · rw [ite_eq_right hs]
      exact SR.pure ⟨rfl, fun _ => by simp [sureEmptyO, hs]⟩
  refine SR.bind hk ?_
  rintro keep _ ⟨rfl, hkeep⟩
  cases keep with
  | true => exact SR.pure ⟨Nat.le_refl _, h, fun e he => Or.inr he⟩
  | false =>
    have hne := hkeep rfl
    refine SR.bind (SR.id st) ?_
    rintro i st1 ⟨rfl, e1⟩
    refine SR.bind (SR.lift (a := ⟨st.idg, [], laz.sure⟩) (Q := fun a st' => ⟨st.idg, [], laz.sure⟩ = a ∧ st1 = st')
      (by simp [lazeEntNe, hne]) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine SR.pure ⟨by omega, ?_, ?_⟩
    · exact lazeOK_cons h.sure hne (by omega) h.ent h.way
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl (Nat.le_refl _)
      · exact Or.inr he

/-! ## `+laze-sect` -/

theorem mem_side {f : Nat} {y : Bool} {o : Nat} {laz : Laze LS} {x : LazeEnt LS} (h : x ∈ lazeSide f y o laz) :
    (x.o = o ∧ x.way = [(f, y)] ∧ x.sure = laz.sure ∧ sureEmptyO laz.sure = false) ∨
      ∃ e ∈ laz.ents, x.o = e.o ∧ x.way = (f, y) :: e.way ∧ x.sure = e.sure := by
  unfold lazeSide at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨rfl, hne⟩ := mem_entIf h
    exact Or.inl ⟨rfl, rfl, rfl, hne⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨e, he, rfl, rfl, rfl⟩

/-- **`+laze-sect`** of two lazes with no identifier in common: the sides of the new fork. -/
theorem lazeSect_ret {l0 l1 : Laze LS} {st : RSt LS} (h0 : LazeOK st.idg l0) (h1 : LazeOK st.idg l1)
    (hd : ∀ e0 ∈ l0.ents, ∀ e1 ∈ l1.ents, e0.o ≠ e1.o) :
    SR (lazeSect l0 l1) st (fun l st' => st'.idg = st.idg + 2 ∧ LazeOK st'.idg l ∧
      ∀ e ∈ l.ents, st.idg ≤ e.o ∨ ∃ x ∈ l0.ents ++ l1.ents, x.o = e.o) := by
  have key : ∀ x ∈ lazeSide st.idg true st.idg l0 ++ lazeSide st.idg false (st.idg + 1) l1,
      EntOK (st.idg + 2) x ∧
      ((x.o = st.idg ∧ x.way = [(st.idg, true)]) ∨
       (∃ e ∈ l0.ents, x.o = e.o ∧ x.o < st.idg ∧ x.way = (st.idg, true) :: e.way) ∨
       (x.o = st.idg + 1 ∧ x.way = [(st.idg, false)]) ∨
       (∃ e ∈ l1.ents, x.o = e.o ∧ x.o < st.idg ∧ x.way = (st.idg, false) :: e.way)) := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases mem_side hx with ⟨a, b, c, d⟩ | ⟨e, he, a, b, c⟩
      · exact ⟨⟨by rw [c]; exact h0.sure, by rw [c]; exact d, by omega⟩, Or.inl ⟨a, b⟩⟩
      · have hh := h0.ent e he
        have hlt := hh.2.2
        exact ⟨⟨by rw [c]; exact hh.1, by rw [c]; exact hh.2.1, by omega⟩,
          Or.inr (Or.inl ⟨e, he, a, by omega, b⟩)⟩
    · rcases mem_side hx with ⟨a, b, c, d⟩ | ⟨e, he, a, b, c⟩
      · exact ⟨⟨by rw [c]; exact h1.sure, by rw [c]; exact d, by omega⟩, Or.inr (Or.inr (Or.inl ⟨a, b⟩))⟩
      · have hh := h1.ent e he
        have hlt := hh.2.2
        exact ⟨⟨by rw [c]; exact hh.1, by rw [c]; exact hh.2.1, by omega⟩,
          Or.inr (Or.inr (Or.inr ⟨e, he, a, by omega, b⟩))⟩
  refine ⟨⟨SureO.bunt, lazeSide st.idg true st.idg l0 ++ lazeSide st.idg false (st.idg + 1) l1⟩,
    ⟨st.idg + 2, st.sofs⟩, rfl, rfl, ⟨sureOK_bunt, fun e he => (key e he).1, ?_⟩, ?_⟩
  · intro e1 m1 e2 m2 eo
    rcases (key e1 m1).2 with ⟨a1, b1⟩ | ⟨u, hu, a1, c1, b1⟩ | ⟨a1, b1⟩ | ⟨u, hu, a1, c1, b1⟩ <;>
      rcases (key e2 m2).2 with ⟨a2, b2⟩ | ⟨v, hv, a2, c2, b2⟩ | ⟨a2, b2⟩ | ⟨v, hv, a2, c2, b2⟩ <;>
      first
        | (rw [b1, b2]; done)
        | (exfalso; omega)
        | (rw [b1, b2, h0.way u hu v hv (by omega)]; done)
        | (rw [b1, b2, h1.way u hu v hv (by omega)]; done)
        | (exact absurd (by omega) (hd u hu v hv))
        | (exact absurd (by omega) (hd v hv u hu))
  · intro e he
    rcases (key e he).2 with ⟨a1, b1⟩ | ⟨u, hu, a1, c1, b1⟩ | ⟨a1, b1⟩ | ⟨u, hu, a1, c1, b1⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨u, List.mem_append_left _ hu, a1.symm⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨u, List.mem_append_right _ hu, a1.symm⟩

/-! ## `+laze-lerf` -/

theorem lookOrdO_some {s : SureO LS} (h : SureOK s) : ∃ w, lookOrd s.ned s.lok = some w ∧ NormO w := by
  obtain ⟨w, e⟩ := lookFold_some (looks s.lok) s.ned (fun e => h.2 ((mem_looks _ _).1 e))
  exact ⟨w, e, normO_lookOrd (lok := s.lok) e h.1⟩

theorem lazeWantEnts_some {n : Nat} : ∀ (es : List (LazeEnt LS)) (acc : NeedOrd), (∀ e ∈ es, EntOK n e) →
    NormO acc → ∃ w, lazeWantEnts es acc = some w ∧ NormO w
  | [], acc, _, ha => ⟨acc, rfl, ha⟩
  | e :: r, acc, he, ha => by
    obtain ⟨w, ew, nw⟩ := lookOrdO_some (he e List.mem_cons_self).1
    obtain ⟨w', ew', nw'⟩ := lazeWantEnts_some r (uniOrd acc w)
      (fun x hx => he x (List.mem_cons_of_mem _ hx)) (normO_uni ha nw)
    exact ⟨w', by rw [lazeWantEnts, ew]; exact ew', nw'⟩

theorem lazeSoftOk_some {n : Nat} (sofs : LS) (lo : NeedOrd) : ∀ (es : List (LazeEnt LS)),
    (∀ e ∈ es, EntOK n e) → ∃ b, lazeSoftOk sofs lo es = some b
  | [], _ => ⟨true, rfl⟩
  | e :: r, he => by
    have ih := lazeSoftOk_some sofs lo r (fun x hx => he x (List.mem_cons_of_mem _ hx))
    rw [lazeSoftOk]
    split
    · exact ih
    · obtain ⟨w, ew, -⟩ := lookOrdO_some (he e List.mem_cons_self).1
      rw [ew]
      simp only [Option.bind_some]
      split
      · exact ih
      · exact ⟨false, rfl⟩

theorem normO_of_allocO : ∀ n : NeedOrd, AllocO n → NormO n
  | NeedOrd.pair p q, h => by
    simp only [AllocO] at h
    simp only [NormO]
    exact ⟨h.1, normO_of_allocO p h.2.1, normO_of_allocO q h.2.2⟩
  | NeedOrd.both _ _, h => by simp only [AllocO] at h
  | NeedOrd.lax a b, h => by
    simp only [AllocO] at h
    simp only [NormO]
    exact ⟨normO_of_allocO a h.1, normO_of_allocO b h.2⟩
  | NeedOrd.none, _ => by simp [NormO]
  | NeedOrd.this, _ => by simp [NormO]

/-- **`+laze-lerf` returns** (`+look-ord` under (LOOK0), `+lay-of` under (N10-AXIS)); its laze has no entry. -/
theorem lazeLerf_ret {n : Nat} (sofs : LS) {laz : Laze LS} {q r : Nomm} {lay : Nomm → Lay → Option Lay}
    (h : LazeOK n laz) (hq : ∃ a, lay q Lay.p = some a) (hr : ∃ b, lay r Lay.p = some b) :
    ∃ o, lazeLerf sofs laz q r lay = some o ∧ ∀ l, o = some l → LazeOK n l ∧ l.ents = [] := by
  obtain ⟨w0, e0, n0⟩ := lookOrdO_some (s := (SureO.bunt : SureO LS)) sureOK_bunt
  obtain ⟨w, ew, nw⟩ := lazeWantEnts_some laz.ents w0 h.ent n0
  obtain ⟨a, ea⟩ := hq
  obtain ⟨b, eb⟩ := hr
  obtain ⟨ok, eok⟩ := lazeSoftOk_some sofs (laxOrd w a b) laz.ents h.ent
  have hlo : NormO (laxOrd w a b) := normO_of_allocO _ (laxOrd_alloc _ w a b (Nat.le_refl _))
  have hE : lazeLerf sofs laz q r lay = some (if !ok then Option.none else
      some ⟨⟨uniOrd laz.sure.ned (laxOrd w a b), laz.sure.lok⟩, []⟩) := by
    unfold lazeLerf lazeWant
    simp only [e0, Option.bind_some, ew, ea, eb, eok, Option.map_some]
  refine ⟨_, hE, ?_⟩
  intro l hl
  cases ok with
  | false => simp at hl
  | true =>
    simp at hl
    subst hl
    exact ⟨⟨⟨normO_uni h.sure.1 hlo, h.sure.2⟩, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩, rfl⟩

/-! ## The statics -/

/-- What `+run-shape` asks of the tables for a callee: its flag `pure`, its need (normal), a sock that is not
`%void`, and its entry in the table of shapes (`+callee-rets` of `+lay-of` at a `%6`; without it the crash
`%rets-missing-callee`). -/
def BellOK (env : ShapeEnv) (b : Bell) : Prop :=
  (∃ pu, env.pure b = some pu) ∧ (∃ n, env.need b = some n ∧ NormO n) ∧ b.less ≠ Sock.void ∧
    ∃ r, env.rets b = some r

/-- What `+run-shape` asks of the tables for the bell of a `%mean`: that `+mean-konst` returns on it (`+mean-konst`
takes the bell alone and runs `+eval-finalized` on it; the clause was "its flag `pure`", and the field `k` of the nomm
is not read), a sock that is not `%void`, and its need (normal) ONLY when `+mean-konst` gives nothing (no constant, or
the bell is not pure): with a constant the Hoon takes `[%none ~]` and does not call `+callee-need` (line 5361), and
such a bell may never be compiled. -/
def MeanOK (env : ShapeEnv) (b : Bell) (_k : Option Noun) : Prop :=
  (∃ kon, meanKonstS env b = some kon) ∧ (meanKonstS env b = some false → ∃ n, env.need b = some n ∧ NormO n) ∧
    b.less ≠ Sock.void

/-- `+sound` returns on the nomm, whatever the need. -/
def SndS (env : ShapeEnv) (x : Nomm) : Prop := ∀ ned, ∃ b, soundS env x ned = some b

/-- **(S-STATIC)**: what `+run-shape` reads of the tables, at every node of the nomm: the callee of a direct call
and of a `%mean` (`BellOK`), `+sound` where it is asked (the body of a hint, the two parts of a `%mean`), the axis
of a `%10` not 0.  The soft test of a direct call asks `+cell-sound` of the sock in the info, which reads no
table, so the clause of a `%2` and of a `%7` says nothing of `+sound`. -/
def ShOK (env : ShapeEnv) : Nomm → Prop
  | Nomm.cons p q => ShOK env p ∧ ShOK env q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q info => (∀ b k a, info = some (b, k, a) → BellOK env b) ∧ ShOK env p ∧ ShOK env q
  | Nomm.n3 p => ShOK env p
  | Nomm.n4 p => ShOK env p
  | Nomm.n5 p q => ShOK env p ∧ ShOK env q
  | Nomm.n6 p q r => ShOK env p ∧ ShOK env q ∧ ShOK env r
  | Nomm.n7 p q => ShOK env p ∧ ShOK env q
  | Nomm.n10 a v q => a ≠ 0 ∧ ShOK env v ∧ ShOK env q
  | Nomm.n11s _ q _ => SndS env q ∧ ShOK env q
  | Nomm.n11d _ h q _ => SndS env q ∧ ShOK env h ∧ ShOK env q
  | Nomm.n12 p q => ShOK env p ∧ ShOK env q
  | Nomm.mean p b q _ k => MeanOK env b k ∧ SndS env p ∧ SndS env q ∧ ShOK env p ∧ ShOK env q

/-- **`+lay-of` at `mono` `|` returns** under (S-STATIC): the axis of a `%10` is not 0, and the callee of a
direct call has its entry in the table of shapes. -/
theorem layOfR_shape {env : ShapeEnv} : ∀ (nm : Nomm) (sub : Lay), ShOK env nm → ∃ l, layOfR env.rets nm sub = some l
  | Nomm.cons a b, sub, h => by
    obtain ⟨x, hx⟩ := layOfR_shape a sub h.1
    obtain ⟨y, hy⟩ := layOfR_shape b sub h.2
    exact ⟨Lay.cell x y, by simp only [layOfR, hx, hy, Option.bind_some, Option.map_some]⟩
  | Nomm.n0 _, _, _ => ⟨_, rfl⟩
  | Nomm.n1 _, _, _ => ⟨_, rfl⟩
  | Nomm.n2 _ _ Option.none, _, _ => ⟨_, rfl⟩
  | Nomm.n2 _ _ (some (_, some _, _)), _, _ => ⟨_, rfl⟩
  | Nomm.n2 _ _ (some (b, Option.none, a)), _, h => by
    obtain ⟨r, hr⟩ := (h.1 b Option.none a rfl).2.2.2
    exact ⟨retsLay r, by simp only [layOfR, hr, Option.map_some]⟩
  | Nomm.n3 _, _, _ => ⟨_, rfl⟩
  | Nomm.n4 _, _, _ => ⟨_, rfl⟩
  | Nomm.n5 _ _, _, _ => ⟨_, rfl⟩
  | Nomm.n12 _ _, _, _ => ⟨_, rfl⟩
  | Nomm.n6 _ q r, sub, h => by
    obtain ⟨x, hx⟩ := layOfR_shape q sub h.2.1
    obtain ⟨y, hy⟩ := layOfR_shape r sub h.2.2
    exact ⟨layJoin x y, by simp only [layOfR, hx, hy, Option.bind_some, Option.map_some]⟩
  | Nomm.n7 p q, sub, h => by
    obtain ⟨x, hx⟩ := layOfR_shape p sub h.1
    obtain ⟨y, hy⟩ := layOfR_shape q x h.2
    exact ⟨y, by simp only [layOfR, hx, Option.bind_some, hy]⟩
  | Nomm.n10 a v q, sub, h => by
    obtain ⟨x, hx⟩ := layOfR_shape q sub h.2.2
    obtain ⟨y, hy⟩ := layOfR_shape v sub h.2.1
    obtain ⟨z, hz⟩ := layEdit_some a h.1 x y
    exact ⟨z, by simp only [layOfR, hx, hy, Option.bind_some, hz]⟩
  | Nomm.n11s _ q _, sub, h => by
    obtain ⟨x, hx⟩ := layOfR_shape q sub h.2
    exact ⟨x, by simp only [layOfR, hx]⟩
  | Nomm.n11d _ _ q _, sub, h => by
    obtain ⟨x, hx⟩ := layOfR_shape q sub h.2.2
    exact ⟨x, by simp only [layOfR, hx]⟩
  | Nomm.mean _ _ q _ _, sub, h => by
    obtain ⟨x, hx⟩ := layOfR_shape q sub h.2.2.2.2
    exact ⟨x, by simp only [layOfR, hx]⟩

theorem ShOK.axis {env : ShapeEnv} : ∀ {nm : Nomm}, ShOK env nm → Axis10 nm
  | Nomm.cons _ _, h => ⟨ShOK.axis h.1, ShOK.axis h.2⟩
  | Nomm.n0 _, _ => trivial
  | Nomm.n1 _, _ => trivial
  | Nomm.n2 _ _ _, h => ⟨ShOK.axis h.2.1, ShOK.axis h.2.2⟩
  | Nomm.n3 p, h => ShOK.axis (nm := p) h
  | Nomm.n4 p, h => ShOK.axis (nm := p) h
  | Nomm.n5 _ _, h => ⟨ShOK.axis h.1, ShOK.axis h.2⟩
  | Nomm.n6 _ _ _, h => ⟨ShOK.axis h.1, ShOK.axis h.2.1, ShOK.axis h.2.2⟩
  | Nomm.n7 _ _, h => ⟨ShOK.axis h.1, ShOK.axis h.2⟩
  | Nomm.n10 _ _ _, h => ⟨h.1, ShOK.axis h.2.1, ShOK.axis h.2.2⟩
  | Nomm.n11s _ q _, h => ShOK.axis (nm := q) h.2
  | Nomm.n11d _ _ _ _, h => ⟨ShOK.axis h.2.1, ShOK.axis h.2.2⟩
  | Nomm.n12 _ _, h => ⟨ShOK.axis h.1, ShOK.axis h.2⟩
  | Nomm.mean _ _ _ _ _, h => ⟨ShOK.axis h.2.2.2.1, ShOK.axis h.2.2.2.2⟩

theorem orB_some {x y : Option Bool} (hx : ∃ a, x = some a) (hy : ∃ b, y = some b) : ∃ c, orB x y = some c := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  cases a <;> exact ⟨_, rfl⟩

theorem ShOK.hinted {env : ShapeEnv} : ∀ {nm : Nomm}, ShOK env nm → ∃ b, hinted env.pure nm = some b
  | Nomm.cons _ _, h => orB_some (ShOK.hinted h.1) (ShOK.hinted h.2)
  | Nomm.n0 _, _ => ⟨_, rfl⟩
  | Nomm.n1 _, _ => ⟨_, rfl⟩
  | Nomm.n2 _ _ Option.none, _ => ⟨_, rfl⟩
  | Nomm.n2 _ _ (some (b, k, a)), h => by
    obtain ⟨pu, epu⟩ := (h.1 b k a rfl).1
    exact orB_some ⟨!pu, by rw [epu]; rfl⟩ (orB_some (ShOK.hinted h.2.1) (ShOK.hinted h.2.2))
  | Nomm.n3 p, h => ShOK.hinted (nm := p) h
  | Nomm.n4 p, h => ShOK.hinted (nm := p) h
  | Nomm.n5 _ _, h => orB_some (ShOK.hinted h.1) (ShOK.hinted h.2)
  | Nomm.n6 _ _ _, h => orB_some (ShOK.hinted h.1) (orB_some (ShOK.hinted h.2.1) (ShOK.hinted h.2.2))
  | Nomm.n7 _ _, h => orB_some (ShOK.hinted h.1) (ShOK.hinted h.2)
  | Nomm.n10 _ _ _, h => orB_some (ShOK.hinted h.2.1) (ShOK.hinted h.2.2)
  | Nomm.n11s _ _ _, h => orB_some ⟨_, rfl⟩ (ShOK.hinted h.2)
  | Nomm.n11d _ _ _ _, h => orB_some ⟨_, rfl⟩ (orB_some (ShOK.hinted h.2.1) (ShOK.hinted h.2.2))
  | Nomm.n12 _ _, _ => ⟨_, rfl⟩
  | Nomm.mean _ _ _ _ _, _ => ⟨_, rfl⟩

theorem cellSure_some (sur : NeedOrd) {k : Sock} (hk : k ≠ Sock.void) : ∃ c, cellSure sur k = some c := by
  cases k with
  | void => exact absurd rfl hk
  | mk c d => cases sur <;> cases c <;> cases d <;> exact ⟨_, rfl⟩

theorem needSoft_some : ∀ (ned sur : NeedOrd) (k : Sock), k ≠ Sock.void → ∃ b, needSoft ned sur k = some b
  | NeedOrd.none, _, _, _ => ⟨_, rfl⟩
  | NeedOrd.this, _, _, _ => ⟨_, rfl⟩
  | NeedOrd.lax _ _, _, _, _ => ⟨_, rfl⟩
  | NeedOrd.pair h t, sur, k, hk => by
    obtain ⟨c, ec⟩ := cellSure_some sur hk
    rw [needSoft, ec]
    simp only [Option.bind_some]
    split
    · exact orB_some (needSoft_some h _ _ (hed_ne_void hk)) (needSoft_some t _ _ (tel_ne_void hk))
    · exact ⟨_, rfl⟩
  | NeedOrd.both h t, sur, k, hk => by
    obtain ⟨c, ec⟩ := cellSure_some sur hk
    rw [needSoft, ec]
    simp only [Option.bind_some]
    split
    · exact orB_some (needSoft_some h _ _ (hed_ne_void hk)) (needSoft_some t _ _ (tel_ne_void hk))
    · exact ⟨_, rfl⟩

theorem cellSound_none (a : Sock) : cellSound a NeedOrd.none = true := by
  cases a <;> rfl

/-- The test of the soft branch returns; where it holds, the need is not `%none`. -/
theorem softTest_some {env : ShapeEnv} {p q : Nomm} {b : Bell} {k : Option Noun} {a : Sock} {ned sur : NeedOrd}
    (hb : b.less ≠ Sock.void)
    (hp : ∃ x, hinted env.pure p = some x) (hq : ∃ x, hinted env.pure q = some x) :
    ∃ r, softTest env p q b k a ned sur = some r ∧ (r = true → ned ≠ NeedOrd.none) := by
  unfold softTest
  cases hc : cellSound a ned with
  | true => exact ⟨false, by simp, fun h => by cases h⟩
  | false =>
    obtain ⟨r, er⟩ := orB_some (needSoft_some ned sur b.less hb) (orB_some hp hq)
    refine ⟨r, by simpa using er, fun _ e => ?_⟩
    rw [e, cellSound_none] at hc
    cases hc

/-! ## The join of two sub-runs -/

theorem fromG_nil {e : LazeEnt LS} : ¬ FromG [] e := fun ⟨_, h, _⟩ => nomatch h

theorem FromG.of_eq {G : List (LazeEnt LS)} {x y : LazeEnt LS} (h : FromG G y) (eo : y.o = x.o)
    (ew : y.way = x.way) : FromG G x := by
  obtain ⟨z, hz, d1, d2⟩ := h
  exact ⟨z, hz, d1.trans eo, d2.trans ew⟩

/-- **`+laze-copy` of two sub-runs.**  The entries of the second are new within `[lo, hi)` or come from the goal
`G`; those of the first are new outside `[lo, hi)` or come from `G`; the identifiers of `G` are below `n0`. -/
theorem copy_node {G : List (LazeEnt LS)} {n0 lo hi : Nat} {l1 l2 : Laze LS} {st : RSt LS}
    (hG : WayFn G) (hGlt : ∀ e ∈ G, e.o < n0) (hlo : n0 ≤ lo)
    (h1 : LazeOK st.idg l1) (h2 : LazeOK st.idg l2)
    (hA : ∀ e ∈ l1.ents, ((e.o < lo ∨ hi ≤ e.o) ∧ n0 ≤ e.o) ∨ FromG G e)
    (hB : ∀ e ∈ l2.ents, (lo ≤ e.o ∧ e.o < hi) ∨ FromG G e) :
    SR (lazeCopyM l1 l2) st (fun l st' => st = st' ∧ LazeOK st.idg l ∧ ∀ e ∈ l.ents, Old G n0 e) := by
  have hc : Compat l1.ents l2.ents := by
    intro e1 m1 e2 m2 eo
    rcases hA e1 m1 with ⟨ha, hb⟩ | ⟨x, hx, a1, a2⟩ <;> rcases hB e2 m2 with ⟨hc, hd⟩ | ⟨y, hy, b1, b2⟩
    · exfalso; omega
    · have := hGlt y hy; exfalso; omega
    · have := hGlt x hx; exfalso; omega
    · rw [← a2, ← b2]; exact hG x hx y hy (by omega)
  refine (lazeCopyM_ret h1 h2 hc).mono ?_
  rintro l st' ⟨e, hl, hsub⟩
  refine ⟨e, hl, fun x hx => ?_⟩
  obtain ⟨y, hy, c1, c2⟩ := hsub x hx
  rcases List.mem_append.1 hy with hy | hy
  · rcases hA y hy with ⟨_, hb⟩ | hf
    · exact Or.inl (c1 ▸ hb)
    · exact Or.inr (hf.of_eq c1 c2)
  · rcases hB y hy with ⟨hb, _⟩ | hf
    · exact Or.inl (by omega)
    · exact Or.inr (hf.of_eq c1 c2)

/-- The same where every entry of the first is new, at or above `hi`, and the second was made below `hi`. -/
theorem copy_new {G : List (LazeEnt LS)} {n0 hi : Nat} {l1 l2 : Laze LS} {st : RSt LS}
    (hG : WayFn G) (hGlt : ∀ e ∈ G, e.o < n0) (hn : n0 ≤ hi) (hhi : hi ≤ st.idg)
    (h1 : LazeOK st.idg l1) (h2 : LazeOK hi l2)
    (hA : ∀ e ∈ l1.ents, hi ≤ e.o) (hB : ∀ e ∈ l2.ents, Old G n0 e) :
    SR (lazeCopyM l1 l2) st (fun l st' => st = st' ∧ LazeOK st.idg l ∧ ∀ e ∈ l.ents, Old G n0 e) :=
  copy_node (lo := n0) (hi := hi) hG hGlt (Nat.le_refl _) h1 (h2.mono hhi)
    (fun e he => Or.inl ⟨Or.inr (hA e he), Nat.le_trans hn (hA e he)⟩)
    (fun e he => by
      rcases hB e he with h | h
      · exact Or.inl ⟨h, (h2.ent e he).2.2⟩
      · exact Or.inr h)

/-- **What a sub-run gives back**: `id-gen` does not fall, the invariant, and every entry is new or has the
identifier and the way of an entry of the goal. -/
abbrev SRet (G : List (LazeEnt LS)) (m : SM LS (Laze LS)) (st : RSt LS) : Prop :=
  SR m st (fun l st' => st.idg ≤ st'.idg ∧ LazeOK st'.idg l ∧ ∀ e ∈ l.ents, Old G st.idg e)

/-- The clause of the induction for a sub-nomm: its run returns from every goal with the invariant.  `mi`: the
shape the function returns its product in (`mine.gen`), which the goal `done` reads (`simpleSM`). -/
abbrev RunOK (mi : Rets) (r : GoalS LS → SM LS (Laze LS)) : Prop :=
  ∀ (g : GoalS LS) (st : RSt LS), LazeOK st.idg (simpleSM mi g) → SRet (simpleSM mi g).ents (r g) st

theorem SRet.weaken {G : List (LazeEnt LS)} {m : SM LS (Laze LS)} {st : RSt LS} (h : SRet [] m st) :
    SRet G m st :=
  SR.mono h fun l st' ⟨a, b, c⟩ => ⟨a, b, fun e he => by
    rcases c e he with h | h
    · exact Or.inl h
    · exact absurd h fromG_nil⟩

theorem old_nil {n : Nat} {e : LazeEnt LS} (h : Old [] n e) : n ≤ e.o := by
  rcases h with h | h
  · exact h
  · exact absurd h fromG_nil

/-- Two sub-runs from goals with no entry, `+laze-past` between them, `+laze-copy` (the cases `%5`, `%12`, `%2`
with no bell, a cell under `%pick`). -/
theorem bin_ret {env : ShapeEnv} {p : Nomm} {r1 r2 : SM LS (Laze LS)} {st : RSt LS}
    (h2 : ∀ st, SRet [] r2 st) (h1 : ∀ st, SRet [] r1 st) (hh : ∃ b, hinted env.pure p = some b) :
    SRet [] (do let l2 ← r2; let l2 ← lazePast env l2 p; let l1 ← r1; lazeCopyM l1 l2) st := by
  refine SR.bind (h2 st) ?_
  rintro l2 st1 ⟨m1, ok2, old2⟩
  refine SR.bind (lazePast_ret ok2 hh) ?_
  rintro l2' st2 ⟨m2, ok2', old2'⟩
  refine SR.bind (h1 st2) ?_
  rintro l1 st3 ⟨m3, ok1, old1⟩
  refine (copy_new (G := []) (n0 := st.idg) (hi := st2.idg) (fun _ he => nomatch he) (fun _ he => nomatch he)
    (by omega) m3 ok1 ok2' (fun e he => old_nil (old1 e he)) (fun e he => ?_)).mono ?_
  · rcases old2' e he with h | h
    · exact Or.inl (by omega)
    · exact Or.inl (by have := old_nil (old2 e h); omega)
  · rintro l st' ⟨rfl, hl, ho⟩
    exact ⟨by omega, hl, ho⟩

/-- The two halves of a goal: `+laze-past` of the first, the sub-run of the second, `+laze-past`, the sub-run of
the first, `+laze-copy` (a cell under `%next`, the case `%10`). -/
theorem split_node {env : ShapeEnv} {x y : Nomm} {r1 r2 : GoalS LS → SM LS (Laze LS)} {G : List (LazeEnt LS)}
    {hed tel : Laze LS} {st : RSt LS} (hG : WayFn G) (hGlt : ∀ e ∈ G, e.o < st.idg)
    (okh : LazeOK st.idg hed) (okt : LazeOK st.idg tel) (subh : ∀ e ∈ hed.ents, FromG G e)
    (subt : ∀ e ∈ tel.ents, FromG G e) (h2 : RunOK mi r2) (h1 : RunOK mi r1)
    (hx : ∃ b, hinted env.pure x = some b) (hy : ∃ b, hinted env.pure y = some b) :
    SRet G (do
      let hed ← lazePast env hed x
      let l2 ← r2 (GoalS.next tel)
      let l2 ← lazePast env l2 y
      let l1 ← r1 (GoalS.next hed)
      lazeCopyM l1 l2) st := by
  refine SR.bind (lazePast_ret okh hx) ?_
  rintro hed' st1 ⟨m1, okh', oldh'⟩
  refine SR.bind (h2 (GoalS.next tel) st1 (okt.mono m1)) ?_
  rintro l2 st2 ⟨m2, ok2, old2⟩
  refine SR.bind (lazePast_ret ok2 hy) ?_
  rintro l2' st3 ⟨m3, ok2', old2'⟩
  refine SR.bind (h1 (GoalS.next hed') st3 (okh'.mono (by omega))) ?_
  rintro l1 st4 ⟨m4, ok1, old1⟩
  refine (copy_node (G := G) (n0 := st.idg) (lo := st1.idg) (hi := st3.idg) hG hGlt m1 ok1 (ok2'.mono m4)
    (fun e he => ?_) (fun e he => ?_)).mono ?_
  · rcases old1 e he with h | ⟨z, hz, a1, a2⟩
    · exact Or.inl ⟨Or.inr h, by omega⟩
    · rcases oldh' z hz with h | h
      · have := (okh'.ent z hz).2.2
        exact Or.inl ⟨Or.inl (by omega), by omega⟩
      · exact Or.inr ((subh z h).of_eq a1 a2)
  · rcases old2' e he with h | h
    · exact Or.inl ⟨by omega, (ok2'.ent e he).2.2⟩
    · rcases old2 e h with h' | h'
      · exact Or.inl ⟨h', by have := (ok2.ent e h).2.2; omega⟩
      · exact Or.inr (h'.trans subt)
  · rintro l st' ⟨rfl, hl, ho⟩
    exact ⟨by omega, hl, ho⟩

/-- The case `[^ *]` under `[%next laz]`. -/
theorem consNext_ret {env : ShapeEnv} {p q : Nomm} {rp rq : GoalS LS → SM LS (Laze LS)} {laz : Laze LS}
    {st : RSt LS} (hl : LazeOK st.idg laz) (hq : RunOK mi rq) (hp : RunOK mi rp)
    (hhp : ∃ b, hinted env.pure p = some b) (hhq : ∃ b, hinted env.pure q = some b) :
    SRet laz.ents (consNext env rp rq p q laz) st := by
  obtain ⟨hed, tel, es, okh, okt, subh, subt⟩ := lazeSplit_ret hl
  unfold consNext
  refine SR.bind (SR.lift es (Q := fun a st' => (hed, tel) = a ∧ st = st') ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact split_node hl.way (fun e he => (hl.ent e he).2.2) okh okt subh subt hq hp hhq hhp

/-! ## The case `%6` -/

/-- **The branches of a `%6`** under a goal with no entry: every entry of the result is new. -/
theorem sixBranch_ret {rp rq rr : GoalS LS → SM LS (Laze LS)} {gb : GoalS LS} {st : RSt LS}
    (hgb : (simpleSM mi gb).ents = []) (hok : LazeOK st.idg (simpleSM mi gb)) (hp : RunOK mi rp)
    (hq : RunOK mi rq) (hr : RunOK mi rr) : SRet [] (sixBranch rp rq rr gb) st := by
  unfold sixBranch
  refine SR.bind (hr gb st hok) ?_
  rintro l1 st1 ⟨m1, ok1, old1⟩
  rw [hgb] at old1
  refine SR.bind (hq gb st1 (hok.mono m1)) ?_
  rintro l0 st2 ⟨m2, ok0, old0⟩
  rw [hgb] at old0
  refine SR.bind (lazeSect_ret ok0 (ok1.mono m2) (fun e0 h0 e1 h1 => by
    have a := old_nil (old0 e0 h0)
    have b := (ok1.ent e1 h1).2.2
    omega)) ?_
  rintro lz st3 ⟨e3, oklz, oldlz⟩
  refine SR.bind (hp GoalS.pick st3 (lazeOK_this _)) ?_
  rintro lc st4 ⟨m4, okc, oldc⟩
  refine (copy_new (G := []) (n0 := st.idg) (hi := st3.idg) (fun _ he => nomatch he) (fun _ he => nomatch he)
    (by omega) m4 okc oklz (fun e he => old_nil (oldc e he)) (fun e he => ?_)).mono ?_
  · rcases oldlz e he with h | ⟨z, hz, a1⟩
    · exact Or.inl (by omega)
    · rcases List.mem_append.1 hz with hz | hz
      · exact Or.inl (by have := old_nil (old0 z hz); omega)
      · exact Or.inl (by have := old_nil (old1 z hz); omega)
  · rintro l st' ⟨rfl, hl, ho⟩
    exact ⟨by omega, hl, ho⟩

/-- **The case `%6` under `[%next laz]`.** -/
theorem sixShape_ret {rp rq rr : GoalS LS → SM LS (Laze LS)} {q r : Nomm} {laz : Laze LS} {st : RSt LS}
    {lay : Nomm → Lay → Option Lay}
    (hl : LazeOK st.idg laz) (hq10 : ∃ a, lay q Lay.p = some a) (hr10 : ∃ b, lay r Lay.p = some b)
    (hp : RunOK mi rp) (hq : RunOK mi rq) (hr : RunOK mi rr) : SRet [] (sixShape rp rq rr q r laz lay) st := by
  unfold sixShape
  split
  · refine SR.bind (SR.get st) ?_
    rintro _ _ ⟨rfl, rfl⟩
    obtain ⟨o, eo, ho⟩ := lazeLerf_ret st.sofs hl hq10 hr10
    refine SR.bind (SR.lift eo (Q := fun a st' => o = a ∧ st = st') ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    cases o with
    | none => exact sixBranch_ret rfl (lazeOK_this _) hp hq hr
    | some l => exact sixBranch_ret (ho l rfl).2 (ho l rfl).1 hp hq hr
  · exact sixBranch_ret rfl ⟨hl.sure, (fun _ he => nomatch he), (fun _ he => nomatch he)⟩ hp hq hr

/-! ## The hints, the soft entry -/

theorem SR.ite {α : Type} {c : Prop} [Decidable c] {a b : SM LS α} {st : RSt LS} {Q : α → RSt LS → Prop}
    (ha : c → SR a st Q) (hb : ¬c → SR b st Q) : SR (if c then a else b) st Q := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem bound_old {G : List (LazeEnt LS)} {n i : Nat} {lf : Laze LS} (h : LazeOK i lf) (hi : n ≤ i)
    (ho : ∀ e ∈ lf.ents, Old G n e) : ∀ e ∈ (lazeBound i lf).ents, Old G n e := by
  intro e he
  rcases (lazeBound_ok h).2 e he with h1 | h1
  · exact Or.inl (by omega)
  · exact ho e h1

/-- The body of a hint (`+laze-past-if`, the sub-run, a new identifier), then `k`. -/
theorem hintBody_bind {env : ShapeEnv} {q : Nomm} {r : GoalS LS → SM LS (Laze LS)} {gl : Laze LS} {st : RSt LS}
    {k : Laze LS → Nat → SM LS (Laze LS)} {R : Laze LS → RSt LS → Prop}
    (hg : LazeOK st.idg gl) (hs : SndS env q) (hr : RunOK mi r)
    (hk : ∀ lf i st3, st.idg ≤ i → st3.idg = i + 1 → LazeOK i lf → (∀ e ∈ lf.ents, Old gl.ents st.idg e) →
      SR (k lf i) st3 R) :
    SR (do let gol ← lazePastIf env gl q; let lf ← r (GoalS.next gol); let i ← idS; k lf i) st R := by
  refine SR.bind (lazePastIf_ret hg hs) ?_
  rintro gol st1 ⟨m1, okg, oldg⟩
  refine SR.bind (hr (GoalS.next gol) st1 okg) ?_
  rintro lf st2 ⟨m2, okf, oldf⟩
  refine SR.bind (SR.id st2) ?_
  rintro i st3 ⟨rfl, e3⟩
  refine hk lf _ st3 (by omega) e3 okf (fun e he => ?_)
  rcases oldf e he with h | ⟨z, hz, a1, a2⟩
  · exact Or.inl (by omega)
  · rcases oldg z hz with h | h
    · exact Or.inl (by omega)
    · exact Or.inr ⟨z, h, a1, a2⟩

theorem softLaze_ok {n j : Nat} {ned : NeedOrd} (hn : NormO ned) (hne : ned ≠ NeedOrd.none) (hj : j < n) :
    LazeOK n (⟨SureO.bunt, [⟨j, [], ⟨ned, HoonSet.empty⟩⟩]⟩ : Laze LS) :=
  lazeOK_cons ⟨hn, HoonSet.mem_empty 0⟩ (by simp [sureEmptyO, hne]) hj (fun _ he => nomatch he)
    (fun _ he => nomatch he)

/-- The entry of a soft call (a new identifier, into `sofs`, `+laze-ent-ne`), then `k`: the need is not `%none`,
so `%flat-ne` is not reached. -/
theorem softEnt_bind {α : Type} {ned : NeedOrd} {st : RSt LS} (hne : ned ≠ NeedOrd.none)
    {k : LazeEnt LS → SM LS α} {R : α → RSt LS → Prop}
    (hk : ∀ st', st'.idg = st.idg + 1 → SR (k ⟨st.idg, [], ⟨ned, HoonSet.empty⟩⟩) st' R) :
    SR (do let j ← idS; putSofs j; let e ← shLiftS (lazeEntNe ⟨j, [], ⟨ned, HoonSet.empty⟩⟩); k e) st R := by
  refine SR.bind (SR.id st) ?_
  rintro j st1 ⟨rfl, e1⟩
  refine SR.bind (SR.putSofs _ st1) ?_
  rintro _ st2 e2
  refine SR.bind (SR.lift (a := ⟨st.idg, [], ⟨ned, HoonSet.empty⟩⟩)
    (Q := fun a st' => (⟨st.idg, [], ⟨ned, HoonSet.empty⟩⟩ : LazeEnt LS) = a ∧ st2 = st')
    (by simp [lazeEntNe, sureEmptyO, hne]) ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact hk st2 (by omega)

/-! ## `+run-shape` -/

/-- **`+run-shape` returns** under (S-STATIC), from every goal with the invariant, with the invariant: no crash
site of the arm or of the arms it calls is reached. -/
theorem runShape_ret (env : ShapeEnv) : ∀ (nm : Nomm), ShOK env nm →
    RunOK env.mine (runShape (S := LS) env nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro hs goal st hg
    have hp := ihp hs.1
    have hq := ihq hs.2
    cases goal with
    | pick =>
      rw [runShape]
      exact (bin_ret (fun st => hq (GoalS.next noneL) st (lazeOK_none _))
        (fun st => hp (GoalS.next noneL) st (lazeOK_none _)) hs.1.hinted).weaken
    | done => rw [runShape]; exact consNext_ret hg hq hp hs.1.hinted hs.2.hinted
    | next laz => rw [runShape]; exact consNext_ret hg hq hp hs.1.hinted hs.2.hinted
  | n0 ax =>
    intro hs goal st hg
    rw [runShape]
    refine SR.ite (fun _ => SR.pure ⟨Nat.le_refl _, lazeOK_none _, (fun _ he => nomatch he)⟩) (fun h0 => ?_)
    refine SR.ite (fun _ => SR.pure ⟨Nat.le_refl _, hg, fun e he => Or.inr (FromG.mem he)⟩) (fun h1 => ?_)
    obtain ⟨l, el, ok, sub⟩ := lazeFrom_ret (ax := ax) (by omega) hg
    exact SR.lift el ⟨Nat.le_refl _, ok, fun e he => Or.inr (sub e he)⟩
  | n1 x =>
    intro hs goal st hg
    rw [runShape]
    exact SR.pure ⟨Nat.le_refl _, lazeOK_none _, (fun _ he => nomatch he)⟩
  | n2 p q info ihp ihq =>
    intro hs goal st hg
    have hp := ihp hs.2.1
    have hq := ihq hs.2.2
    cases info with
    | none =>
      rw [runShape]
      exact (bin_ret (fun st => hq (GoalS.next thisL) st (lazeOK_this _))
        (fun st => hp (GoalS.next thisL) st (lazeOK_this _)) hs.2.1.hinted).weaken
    | some bk =>
      obtain ⟨b, k, a⟩ := bk
      obtain ⟨⟨pu, epu⟩, ⟨nb, enb, nnb⟩, hless, -⟩ := hs.1 b k a rfl
      rw [runShape.eq_def]
      dsimp only
      refine SR.bind (SR.lift epu (Q := fun a st' => pu = a ∧ st = st') ⟨rfl, rfl⟩) ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine SR.bind (Q := fun lf st' => st.idg ≤ st'.idg ∧ LazeOK st'.idg lf ∧ ∀ e ∈ lf.ents, st.idg ≤ e.o)
        ?_ ?_
      · refine SR.ite (fun _ => SR.pure ⟨Nat.le_refl _, lazeOK_none _, (fun _ he => nomatch he)⟩) (fun _ => ?_)
        exact (hq (GoalS.next noneL) st (lazeOK_none _)).mono
          (fun l st' ⟨a, b, c⟩ => ⟨a, b, fun e he => old_nil (c e he)⟩)
      rintro lf st1 ⟨m1, okf, oldf⟩
      refine SR.bind (lazePast_ret okf hs.2.1.hinted) ?_
      rintro lf' st2 ⟨m2, okf', oldf'⟩
      refine SR.bind (Q := fun ls st3 => st2.idg ≤ st3.idg ∧ LazeOK st3.idg ls ∧ ∀ e ∈ ls.ents, st2.idg ≤ e.o)
        ?_ ?_
      · refine SR.ite (fun _ => ?_) (fun _ => ?_)
        · exact (hp (GoalS.next noneL) st2 (lazeOK_none _)).mono
            (fun l st' ⟨a, b, c⟩ => ⟨a, b, fun e he => old_nil (c e he)⟩)
        · refine SR.bind (Q := fun ned st' => st2 = st' ∧ NormO ned) ?_ ?_
          · cases k with
            | none => exact SR.lift enb ⟨rfl, nnb⟩
            | some kn =>
              cases kn with
              | atom _ => exact SR.lift enb ⟨rfl, nnb⟩
              | cell x y => exact SR.pure ⟨rfl, by simp [NormO]⟩
          · rintro ned _ ⟨rfl, hned⟩
            obtain ⟨sf, esf, hsf⟩ := softTest_some (ned := ned)
              (sur := if env.jet b then NeedOrd.none else env.sure b) (k := k) (a := a) hless
              hs.2.1.hinted hs.2.2.hinted
            refine SR.bind (SR.lift esf (Q := fun a st' => sf = a ∧ st2 = st') ⟨rfl, rfl⟩) ?_
            rintro _ _ ⟨rfl, rfl⟩
            cases sf with
            | false =>
              exact (hp (GoalS.next (nedL ned)) st2 (lazeOK_ned _ hned)).mono
                (fun l st' ⟨a, b, c⟩ => ⟨a, b, fun e he => old_nil (c e he)⟩)
            | true =>
              refine softEnt_bind (hsf rfl) (fun st' e' => ?_)
              refine (hp (GoalS.next ⟨SureO.bunt, [_]⟩) st' (softLaze_ok hned (hsf rfl) (by omega))).mono ?_
              rintro l st'' ⟨a, b, c⟩
              refine ⟨by omega, b, fun e he => ?_⟩
              rcases c e he with h | ⟨z, hz, a1, a2⟩
              · omega
              · have hz' : z = _ := List.mem_singleton.1 hz
                subst hz'
                exact Nat.le_of_eq a1
      · rintro ls st3 ⟨m3, okls, oldls⟩
        refine (copy_new (G := (simpleSM env.mine goal).ents) (n0 := st.idg) (hi := st2.idg) hg.way
          (fun e he => (hg.ent e he).2.2) (by omega) m3 okls okf' oldls (fun e he => ?_)).mono ?_
        · rcases oldf' e he with h | h
          · exact Or.inl (by omega)
          · exact Or.inl (oldf e h)
        · rintro l st' ⟨rfl, hl, ho⟩
          exact ⟨by omega, hl, ho⟩
  | n3 p ih =>
    intro hs goal st hg
    have hp := ih hs
    cases goal with
    | next l =>
      rw [runShape]
      exact SR.ite (fun _ => hp _ st hg) (fun _ => (hp (GoalS.next thisL) st (lazeOK_this _)).weaken)
    | pick => rw [runShape]; exact hp (GoalS.next thisL) st (lazeOK_this _); nofun
    | done => rw [runShape]; exact hp (GoalS.next thisL) st (lazeOK_this _); nofun
  | n4 p ih =>
    intro hs goal st hg
    rw [runShape]
    exact (ih hs (GoalS.next thisL) st (lazeOK_this _)).weaken
  | n5 p q ihp ihq =>
    intro hs goal st hg
    have hp := ihp hs.1
    have hq := ihq hs.2
    rw [runShape]
    exact (bin_ret (fun st => hq (GoalS.next thisL) st (lazeOK_this _))
      (fun st => hp (GoalS.next thisL) st (lazeOK_this _)) hs.1.hinted).weaken
  | n6 p q r ihp ihq ihr =>
    intro hs goal st hg
    have hp := ihp hs.1
    have hq := ihq hs.2.1
    have hr := ihr hs.2.2
    cases goal with
    | next laz =>
      rw [runShape]
      exact (sixShape_ret hg (layOfR_shape q Lay.p hs.2.1) (layOfR_shape r Lay.p hs.2.2) hp hq hr).weaken
    | pick => rw [runShape]; exact (sixBranch_ret rfl hg hp hq hr).weaken; nofun
    | done => rw [runShape]; exact (sixBranch_ret rfl hg hp hq hr).weaken; nofun
  | n7 p q ihp ihq =>
    intro hs goal st hg
    have hp := ihp hs.1
    have hq := ihq hs.2
    rw [runShape]
    refine SR.bind (hq goal st hg) ?_
    rintro l st1 ⟨m1, ok, old⟩
    refine (hp (GoalS.next l) st1 ok).mono ?_
    rintro l' st2 ⟨m2, ok', old'⟩
    refine ⟨by omega, ok', fun e he => ?_⟩
    rcases old' e he with h | h
    · exact Or.inl (by omega)
    · exact Old.trans h old
  | n10 a v q ihv ihq =>
    intro hs goal st hg
    have hv := ihv hs.2.1
    have hq := ihq hs.2.2
    rw [runShape]
    obtain ⟨don, rec, es, okd, okr, subd, subr⟩ := lazeInto_ret hs.1 hg
    refine SR.bind (SR.lift es (Q := fun x st' => (don, rec) = x ∧ st = st') ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact split_node hg.way (fun e he => (hg.ent e he).2.2) okr okd subr subd hv hq hs.2.1.hinted hs.2.2.hinted
  | n11s tag q body ih =>
    intro hs goal st hg
    have hq := ih hs.2
    rw [runShape]
    refine SR.ite (fun _ => hq goal st hg) (fun _ => ?_)
    refine hintBody_bind hg hs.1 hq (fun lf i st3 hi e3 okf oldf => ?_)
    refine SR.pure ⟨by omega, ?_, bound_old okf hi oldf⟩
    rw [e3]
    exact (lazeBound_ok okf).1
  | n11d tag h q body ihh ihq =>
    intro hs goal st hg
    have hh := ihh hs.2.1
    have hq := ihq hs.2.2
    rw [runShape]
    refine SR.ite (fun _ => ?_) (fun _ => ?_)
    · refine SR.bind (hq goal st hg) ?_
      rintro lf st1 ⟨m1, okf, oldf⟩
      refine SR.ite (fun _ => SR.pure ⟨m1, okf, oldf⟩) (fun _ => ?_)
      refine SR.bind (lazePast_ret okf hs.2.1.hinted) ?_
      rintro lf' st2 ⟨m2, okf', oldf'⟩
      refine SR.bind (hh (GoalS.next noneL) st2 (lazeOK_none _)) ?_
      rintro lt st3 ⟨m3, okt, oldt⟩
      refine (copy_new (G := (simpleSM env.mine goal).ents) (n0 := st.idg) (hi := st2.idg) hg.way
        (fun e he => (hg.ent e he).2.2) (by omega) m3 okt okf' (fun e he => old_nil (oldt e he))
        (fun e he => ?_)).mono ?_
      · rcases oldf' e he with h | h
        · exact Or.inl (by omega)
        · exact oldf e h
      · rintro l st' ⟨rfl, hl, ho⟩
        exact ⟨by omega, hl, ho⟩
    · refine hintBody_bind hg hs.1 hq (fun lf i st3 hi e3 okf oldf => ?_)
      refine SR.bind (hh (GoalS.next thisL) st3 (lazeOK_this _)) ?_
      rintro lt st4 ⟨m4, okt, oldt⟩
      refine (copy_new (G := (simpleSM env.mine goal).ents) (n0 := st.idg) (hi := st3.idg) hg.way
        (fun e he => (hg.ent e he).2.2) (by omega) m4 okt (by rw [e3]; exact (lazeBound_ok okf).1)
        (fun e he => old_nil (oldt e he)) (bound_old okf hi oldf)).mono ?_
      rintro l st' ⟨rfl, hl, ho⟩
      exact ⟨by omega, hl, ho⟩
  | n12 p q ihp ihq =>
    intro hs goal st hg
    have hp := ihp hs.1
    have hq := ihq hs.2
    rw [runShape]
    exact (bin_ret (fun st => hq (GoalS.next thisL) st (lazeOK_this _))
      (fun st => hp (GoalS.next thisL) st (lazeOK_this _)) hs.1.hinted).weaken
  | mean p b q body k ihp ihq =>
    intro hs goal st hg
    obtain ⟨⟨⟨kon, ekon⟩, hneed, hless⟩, hsp, hsq, hshp, hshq⟩ := hs
    have hp := ihp hshp
    have hq := ihq hshq
    rw [runShape]
    refine hintBody_bind hg hsq hq (fun lf i st3 hi e3 okf oldf => ?_)
    refine SR.bind (SR.lift ekon (Q := fun a st' => kon = a ∧ st3 = st') ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine SR.bind (Q := fun ned st' => st3 = st' ∧ NormO ned) ?_ ?_
    · refine SR.ite (fun _ => SR.pure ⟨rfl, by simp [NormO]⟩) (fun hk => ?_)
      obtain ⟨nb, enb, nnb⟩ := hneed (by rw [ekon]; simpa using hk)
      exact SR.lift enb ⟨rfl, nnb⟩
    rintro ned _ ⟨rfl, hned⟩
    obtain ⟨sv, esv⟩ := hsp ned
    refine SR.bind (SR.lift esv (Q := fun a st' => sv = a ∧ st3 = st') ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine SR.bind (Q := fun la st' => st3.idg ≤ st'.idg ∧ LazeOK st'.idg la ∧ ∀ e ∈ la.ents, st3.idg ≤ e.o)
      ?_ ?_
    · cases sv with
      | true => exact SR.pure ⟨Nat.le_refl _, lazeOK_ned _ hned, (fun _ he => nomatch he)⟩
      | false =>
        have hne : ned ≠ NeedOrd.none := fun e => by rw [e, soundS_none] at esv; cases esv
        refine softEnt_bind hne (fun st' e' => ?_)
        refine SR.pure ⟨by omega, softLaze_ok hned hne (by omega), fun e he => ?_⟩
        rw [List.mem_singleton] at he
        subst he
        exact Nat.le_refl _
    rintro la st4 ⟨m4, okla, oldla⟩
    refine SR.bind (hp (GoalS.next la) st4 okla) ?_
    rintro lt st5 ⟨m5, okt, oldt⟩
    refine (copy_new (G := (simpleSM env.mine goal).ents) (n0 := st.idg) (hi := st3.idg) hg.way
      (fun e he => (hg.ent e he).2.2) (by omega) (by omega) okt (by rw [e3]; exact (lazeBound_ok okf).1)
      (fun e he => ?_) (bound_old okf hi oldf)).mono ?_
    · rcases oldt e he with h | ⟨z, hz, a1, a2⟩
      · omega
      · have := oldla z hz
        omega
    · rintro l st' ⟨rfl, hl, ho⟩
      exact ⟨by omega, hl, ho⟩

/-- **`+run-shape` of `member` in a sweep returns** (goal `%done`, the start state of the arm), with the
invariant of its laze. -/
theorem runShape_done {env : ShapeEnv} {nm : Nomm} (hs : ShOK env nm) :
    ∃ l st, runShape (S := LS) env nm GoalS.done rsSt0 = some (l, st) ∧ LazeOK st.idg l := by
  obtain ⟨l, st, e, -, ok, -⟩ := runShape_ret env nm hs GoalS.done rsSt0
    (lazeOK_done _ env.mine)
  exact ⟨l, st, e, ok⟩

/-! ## The collapses and `member` in a sweep -/

/-- **`+laze-to-inter1` returns** on a laze of the invariant. -/
theorem lazeToI1_ok {n : Nat} {laz : Laze LS} (h : LazeOK n laz) : ∃ t, lazeToI1 laz = some t ∧ allN t := by
  unfold lazeToI1 waysFuel
  refine waysToI1_ok _ _ _ _ (fun e he => ?_) h.sure.1 h.sure.2
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  exact ⟨Nat.lt_succ_of_le (le_foldl_max _ 0 _ (Or.inl (List.mem_map.2 ⟨_, he, rfl⟩))), (h.ent x hx).1.1,
    (h.ent x hx).1.2⟩

/-- **`+laze-collapse` returns**, to its fixed point within the model's fuel. -/
theorem lazeCollapseT_ret {n : Nat} {laz : Laze LS} (less : Lore) (h : LazeOK n laz) :
    ∃ o, lazeCollapseT laz less = some o ∧ AllocB o := by
  obtain ⟨t1, h1, a1⟩ := lazeToI1_ok h
  obtain ⟨t2, h2, a2⟩ := i12_ok less.les t1 a1
  obtain ⟨o, ho⟩ := inter2Collapse_ret less t2 a2 (k := fixFuel t2)
    (by unfold fixFuel; rw [hB_eq_wB]; exact Nat.le_refl _)
  refine ⟨laxOut true o, ?_, laxOut_alloc _ _⟩
  unfold lazeCollapseT lazeCollapse
  rw [h1]
  simp only [Option.bind_some, h2, colFuel, ho, Option.map_some]

/-- **`+laze-may` returns.** -/
theorem lazeMay_ret {n : Nat} {laz : Laze LS} (less : Cape) (h : LazeOK n laz) :
    ∃ o, lazeMay laz less = some o ∧ AllocB o := by
  obtain ⟨t1, h1, a1⟩ := lazeToI1_ok h
  obtain ⟨t2, h2, a2⟩ := i12_ok less t1 a1
  exact ⟨laxOut true (mayGo t2), by unfold lazeMay; rw [h1]; simp only [Option.bind_some, h2, Option.map_some],
    laxOut_alloc _ _⟩

theorem noLaxO_of_allocB : ∀ n : NeedOrd, AllocB n → NoLaxO n
  | NeedOrd.pair p q, h => by
    simp only [AllocB] at h
    simp only [NoLaxO]
    exact ⟨noLaxO_of_allocB p h.2.1, noLaxO_of_allocB q h.2.2⟩
  | NeedOrd.both p q, h => by
    simp only [AllocB] at h
    simp only [NoLaxO]
    exact ⟨noLaxO_of_allocB p h.2.1, noLaxO_of_allocB q h.2.2⟩
  | NeedOrd.lax _ _, h => by simp only [AllocB] at h
  | NeedOrd.none, _ => by simp [NoLaxO]
  | NeedOrd.this, _ => by simp [NoLaxO]

theorem ordFits_some : ∀ (n : NeedOrd) (d : Noun), NoLaxO n → ∃ b, ordFits n d = some b
  | NeedOrd.none, _, _ => ⟨true, by simp [ordFits]⟩
  | NeedOrd.this, _, _ => ⟨true, by simp [ordFits]⟩
  | NeedOrd.lax _ _, _, h => by simp only [NoLaxO] at h
  | NeedOrd.pair _ _, Noun.atom _, _ => ⟨false, by simp [ordFits]⟩
  | NeedOrd.pair p q, Noun.cell a b, h => by
    simp only [NoLaxO] at h
    obtain ⟨x, ex⟩ := ordFits_some p a h.1
    obtain ⟨y, ey⟩ := ordFits_some q b h.2
    cases x
    · exact ⟨false, by simp [ordFits, ex]⟩
    · exact ⟨y, by simp [ordFits, ex, ey]⟩
  | NeedOrd.both _ _, Noun.atom _, _ => ⟨false, by simp [ordFits]⟩
  | NeedOrd.both p q, Noun.cell a b, h => by
    simp only [NoLaxO] at h
    obtain ⟨x, ex⟩ := ordFits_some p a h.1
    obtain ⟨y, ey⟩ := ordFits_some q b h.2
    cases x
    · exact ⟨false, by simp [ordFits, ex]⟩
    · exact ⟨y, by simp [ordFits, ex, ey]⟩

theorem bakeTestO_some {n : NeedOrd} (h : NoLaxO n) (k : Sock) : ∃ b, bakeTest (ordFits n) k = some b := by
  cases k with
  | void => exact ⟨false, rfl⟩
  | mk c d =>
    simp only [bakeTest]
    split
    · exact ordFits_some n d h
    · exact ⟨false, rfl⟩

/-- **`+bake-need-ord` returns** on a shape with no `%lax` (`%lax-in-a-shape` is not reached). -/
theorem bakeNeedOrd_ret : ∀ (n : NeedOrd) (k : Sock), NoLaxO n → ∃ r, bakeNeedOrd n k = some r ∧ NoLaxO r
  | NeedOrd.none, k, h => by
    obtain ⟨b, eb⟩ := bakeTestO_some h k
    exact ⟨NeedOrd.none, by simp [bakeNeedOrd, eb], by simp [NoLaxO]⟩
  | NeedOrd.this, k, h => by
    obtain ⟨b, eb⟩ := bakeTestO_some h k
    cases b
    · exact ⟨NeedOrd.this, by simp [bakeNeedOrd, eb], by simp [NoLaxO]⟩
    · exact ⟨NeedOrd.none, by simp [bakeNeedOrd, eb], by simp [NoLaxO]⟩
  | NeedOrd.lax _ _, _, h => by simp only [NoLaxO] at h
  | NeedOrd.pair p q, k, h => by
    obtain ⟨b, eb⟩ := bakeTestO_some h k
    have h' := h
    simp only [NoLaxO] at h'
    obtain ⟨l, el, nl⟩ := bakeNeedOrd_ret p (So.hed k) h'.1
    obtain ⟨r, er, nr⟩ := bakeNeedOrd_ret q (So.tel k) h'.2
    cases b
    · refine ⟨Compiler.consOrd l r, by simp [bakeNeedOrd, eb, el, er], ?_⟩
      unfold Compiler.consOrd
      split
      · simp [NoLaxO]
      · simp only [NoLaxO]; exact ⟨nl, nr⟩
    · exact ⟨NeedOrd.none, by simp [bakeNeedOrd, eb], by simp [NoLaxO]⟩
  | NeedOrd.both p q, k, h => by
    obtain ⟨b, eb⟩ := bakeTestO_some h k
    have h' := h
    simp only [NoLaxO] at h'
    obtain ⟨l, el, nl⟩ := bakeNeedOrd_ret p (So.hed k) h'.1
    obtain ⟨r, er, nr⟩ := bakeNeedOrd_ret q (So.tel k) h'.2
    cases b
    · by_cases hc : l = NeedOrd.none ∧ r = NeedOrd.none
      · exact ⟨NeedOrd.this, by simp [bakeNeedOrd, eb, el, er, Compiler.consOrd, hc], by simp [NoLaxO]⟩
      · exact ⟨NeedOrd.both l r, by simp [bakeNeedOrd, eb, el, er, Compiler.consOrd, hc],
          by simp only [NoLaxO]; exact ⟨nl, nr⟩⟩
    · exact ⟨NeedOrd.none, by simp [bakeNeedOrd, eb], by simp [NoLaxO]⟩

/-- **The run of `member` in a sweep returns** (`+run-shape`, `+laze-collapse` or `+laze-may`, `+bake-need-ord`,
`+sure-of`), under (S-STATIC) at a sock that is not `%void`; its shape has no `%lax`. -/
theorem sweepRes_ret {senv : ShapeEnv} {nm : Nomm} (must : Bool) {less : Sock} (hl : less ≠ Sock.void)
    (hs : ShOK senv nm) : ∃ r, sweepRes senv must nm less hel fre = some r ∧ NoLaxO r.shape := by
  cases less with
  | void => exact absurd rfl hl
  | mk cape dat =>
    obtain ⟨l, st, erun, ok⟩ := runShape_done hs
    have hcol : ∃ col, (if must then lazeCollapseH l ⟨cape, hel⟩ fre else lazeMayH l cape fre) = some col ∧
        AllocB col := by
      cases must with
      | true =>
        obtain ⟨o, ho, ao⟩ := lazeCollapseT_ret ⟨cape, hel⟩ ok
        obtain ⟨m, hm, am⟩ := heldOut_alloc o fre ao
        exact ⟨m, by simp only [↓reduceIte, lazeCollapseH, ho, Option.bind_some, hm], am⟩
      | false =>
        obtain ⟨o, ho, ao⟩ := lazeMay_ret cape ok
        obtain ⟨m, hm, am⟩ := heldOut_alloc o fre ao
        exact ⟨m, by simp only [Bool.false_eq_true, ↓reduceIte, lazeMayH, ho, Option.bind_some, hm], am⟩
    obtain ⟨col, ecol, acol⟩ := hcol
    obtain ⟨shape, eshape, nshape⟩ := bakeNeedOrd_ret col (Sock.mk cape dat) (noLaxO_of_allocB col acol)
    obtain ⟨sur, esur⟩ := sureOfS_ret l.sure.ned l.sure.lok cape ok.sure.1 ok.sure.2
    refine ⟨⟨shape, sur, l, st, col⟩, ?_, nshape⟩
    unfold sweepRes
    simp only [erun, Option.bind_some, ecol, eshape, esur, Option.map_some]

/-- **`member` in a sweep returns** (the modes `%must` and `%may`): under (S-STATIC), at a bell whose sock is not
`%void`, with a previous shape that is strictly normal. -/
theorem memberSweep_ret {senv : ShapeEnv} {b : Bell} {nm : Nomm} (must keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (hb : b.less ≠ Sock.void) (hs : ShOK senv nm) (hprev : ∀ p, prev = some p → SNormO p) :
    ∃ o, memberSweep senv b nm hel fre must keep was prev topB = some o := by
  obtain ⟨r, er, nr⟩ := sweepRes_ret (hel := hel) (fre := fre) must hb hs
  have sr := sweepRes_norm er
  unfold memberSweep
  cases hbl : b.less with
  | void => exact absurd hbl hb
  | mk cape dat =>
    rw [hbl] at er
    simp only [er, Option.bind_some]
    cases prev with
    | none => exact ⟨_, rfl⟩
    | some p =>
      obtain ⟨k, ek⟩ := Option.isSome_iff_exists.mp
        (msgOrdKept_some r.shape p ⟨cape, hel⟩ nr (snormO_noLaxO p (hprev p rfl)))
      obtain ⟨np, enp, -⟩ := heldOut_snormE k fre (msgOrdKept_norm sr (hprev p rfl) ek)
      exact ⟨_, by simp only [ek, Option.bind_some, enp, Option.map_some]; rfl⟩

/-! ## (S-STATIC) from its clauses -/

theorem needOrdEdit_some : ∀ (axe : Nat) (ned : NeedOrd), axe ≠ 0 → ∃ e, needOrdEdit axe ned = some e := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned ha
    rw [needOrdEdit.eq_def]
    by_cases h1 : axe = 1
    · rw [ite_eq_left h1]; exact ⟨_, rfl⟩
    · rw [ite_eq_right h1]
      cases ned with
      | none => exact ⟨_, rfl⟩
      | this => exact ⟨_, rfl⟩
      | lax _ _ => exact ⟨_, rfl⟩
      | pair h t =>
        dsimp only
        rw [dite_eq_right (by omega)]
        split
        · obtain ⟨e, ee⟩ := ih _ (mas_lt axe (by omega)) h (mas_ne0 (by omega))
          exact ⟨_, by rw [ee]; rfl⟩
        · obtain ⟨e, ee⟩ := ih _ (mas_lt axe (by omega)) t (mas_ne0 (by omega))
          exact ⟨_, by rw [ee]; rfl⟩
      | both h t =>
        dsimp only
        rw [dite_eq_right (by omega)]
        split
        · obtain ⟨e, ee⟩ := ih _ (mas_lt axe (by omega)) h (mas_ne0 (by omega))
          exact ⟨_, by rw [ee]; rfl⟩
        · obtain ⟨e, ee⟩ := ih _ (mas_lt axe (by omega)) t (mas_ne0 (by omega))
          exact ⟨_, by rw [ee]; rfl⟩

theorem andO_some {x y : Option Bool} (hx : ∃ a, x = some a) (hy : ∃ b, y = some b) : ∃ c, andO x y = some c := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  cases a <;> exact ⟨_, rfl⟩

/-- The bells of the direct calls of a nomm (the `info` of its `%2`s). -/
def infoB : Nomm → List Bell
  | Nomm.cons p q => infoB p ++ infoB q
  | Nomm.n0 _ => []
  | Nomm.n1 _ => []
  | Nomm.n2 p q (some (b, _)) => b :: (infoB p ++ infoB q)
  | Nomm.n2 p q Option.none => infoB p ++ infoB q
  | Nomm.n3 p => infoB p
  | Nomm.n4 p => infoB p
  | Nomm.n5 p q => infoB p ++ infoB q
  | Nomm.n6 p q r => infoB p ++ (infoB q ++ infoB r)
  | Nomm.n7 p q => infoB p ++ infoB q
  | Nomm.n10 _ v q => infoB v ++ infoB q
  | Nomm.n11s _ q _ => infoB q
  | Nomm.n11d _ h q _ => infoB h ++ infoB q
  | Nomm.n12 p q => infoB p ++ infoB q
  | Nomm.mean p _ q _ _ => infoB p ++ infoB q

/-- One depth of `+sound-far` returns: no `%10` at the axis 0, and code for every direct callee (unless the depth
is 0) on which the next depth returns. -/
theorem sfAt_some {cod : Bell → Option Nomm} {dep : Nat} {rec : Nomm → NeedOrd → Option Bool} :
    ∀ (nm : Nomm) (ned : NeedOrd), Axis10 nm →
      (∀ b ∈ infoB nm, dep = 0 ∨ ∃ m, cod b = some m ∧ ∀ ned, ∃ r, rec m ned = some r) →
      ∃ r, sfAt cod dep rec nm ned = some r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro ned h10 hc
    have h1 := fun n => ihp n h10.1 (fun b hb => hc b (List.mem_append_left _ hb))
    have h2 := fun n => ihq n h10.2 (fun b hb => hc b (List.mem_append_right _ hb))
    cases ned <;> simp only [sfAt] <;> first | exact ⟨_, rfl⟩ | exact andO_some (h1 _) (h2 _)
  | n0 a => intro ned _ _; cases ned <;> simp only [sfAt] <;> exact ⟨_, rfl⟩
  | n1 x => intro ned _ _; cases ned <;> simp only [sfAt] <;> exact ⟨_, rfl⟩
  | n2 p q info ihp ihq =>
    intro ned h10 hc
    cases info with
    | none => cases ned <;> simp only [sfAt] <;> exact ⟨_, rfl⟩
    | some bk =>
      obtain ⟨b, k⟩ := bk
      have hb := hc b List.mem_cons_self
      cases ned <;> simp only [sfAt] <;> first
        | exact ⟨_, rfl⟩
        | (rcases hb with h0 | ⟨m, em, hm⟩
           · rw [ite_eq_left h0]; exact ⟨_, rfl⟩
           · split
             · exact ⟨_, rfl⟩
             · rw [em]; exact hm _)
  | n3 p ih => intro ned _ _; cases ned <;> simp only [sfAt] <;> exact ⟨_, rfl⟩
  | n4 p ih => intro ned _ _; cases ned <;> simp only [sfAt] <;> exact ⟨_, rfl⟩
  | n5 p q ihp ihq => intro ned _ _; cases ned <;> simp only [sfAt] <;> exact ⟨_, rfl⟩
  | n6 p q r ihp ihq ihr =>
    intro ned h10 hc
    have h2 := fun n => ihq n h10.2.1 (fun b hb => hc b (List.mem_append_right _ (List.mem_append_left _ hb)))
    have h3 := fun n => ihr n h10.2.2 (fun b hb => hc b (List.mem_append_right _ (List.mem_append_right _ hb)))
    cases ned <;> simp only [sfAt] <;> first | exact ⟨_, rfl⟩ | exact andO_some (h2 _) (h3 _)
  | n7 p q ihp ihq =>
    intro ned h10 hc
    have h2 := fun n => ihq n h10.2 (fun b hb => hc b (List.mem_append_right _ hb))
    cases ned <;> simp only [sfAt] <;> first | exact ⟨_, rfl⟩ | exact h2 _
  | n10 a v q ihv ihq =>
    intro ned h10 hc
    have h1 := fun n => ihv n h10.2.1 (fun b hb => hc b (List.mem_append_left _ hb))
    have h2 := fun n => ihq n h10.2.2 (fun b hb => hc b (List.mem_append_right _ hb))
    cases ned <;> simp only [sfAt] <;> first
      | exact ⟨_, rfl⟩
      | (obtain ⟨e, ee⟩ := needOrdEdit_some a _ h10.1
         rw [ee]
         exact andO_some (h1 _) (h2 _))
  | n11s tag q body ih =>
    intro ned h10 hc
    have h2 := fun n => ih n h10 hc
    cases ned <;> simp only [sfAt] <;> first | exact ⟨_, rfl⟩ | exact h2 _
  | n11d tag h q body ihh ihq =>
    intro ned h10 hc
    have h2 := fun n => ihq n h10.2 (fun b hb => hc b (List.mem_append_right _ hb))
    cases ned <;> simp only [sfAt] <;> first | exact ⟨_, rfl⟩ | exact h2 _
  | n12 p q ihp ihq => intro ned _ _; cases ned <;> simp only [sfAt] <;> exact ⟨_, rfl⟩
  | mean p b q body k ihp ihq =>
    intro ned h10 hc
    have h2 := fun n => ihq n h10.2 (fun b hb => hc b (List.mem_append_right _ hb))
    cases ned <;> simp only [sfAt] <;> first | exact ⟨_, rfl⟩ | exact h2 _

/-- **(SOUND-COD)** to depth `d`: no `%10` at the axis 0, and every direct callee has code with the same one
depth less. -/
def SndD (cod : Bell → Option Nomm) : Nat → Nomm → Prop
  | 0, nm => Axis10 nm
  | d + 1, nm => Axis10 nm ∧ ∀ b ∈ infoB nm, ∃ m, cod b = some m ∧ SndD cod d m

/-- **`+sound-far` returns** under (SOUND-COD). -/
theorem soundFar_some {cod : Bell → Option Nomm} : ∀ (d : Nat) (nm : Nomm), SndD cod d nm →
    ∀ ned, ∃ r, soundFar cod d nm ned = some r
  | 0, nm, h, ned => by
    rw [soundFar]
    exact sfAt_some nm ned h (fun _ _ => Or.inl rfl)
  | d + 1, nm, h, ned => by
    rw [soundFar]
    exact sfAt_some nm ned h.1 (fun b hb => by
      obtain ⟨m, em, hm⟩ := h.2 b hb
      exact Or.inr ⟨m, em, soundFar_some d m hm⟩)

theorem sndS_of {env : ShapeEnv} {nm : Nomm} (h : SndD env.cod 3 nm) : SndS env nm :=
  fun ned => soundFar_some 3 nm h ned

theorem SndD.sub {cod : Bell → Option Nomm} {d : Nat} {nm x : Nomm} (h : SndD cod (d + 1) nm)
    (ha : Axis10 nm → Axis10 x) (hb : ∀ b ∈ infoB x, b ∈ infoB nm) : SndD cod (d + 1) x :=
  ⟨ha h.1, fun b hx => h.2 b (hb b hx)⟩

/-- **(S-CALLED)**: the callee of every direct call and of every `%mean` of the nomm has what `+run-shape` asks of
the tables (`BellOK`; for a `%mean`, `MeanOK`: the need only when `+mean-konst` gives nothing). -/
def CalledS (env : ShapeEnv) : Nomm → Prop
  | Nomm.cons p q => CalledS env p ∧ CalledS env q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q info => (∀ b k a, info = some (b, k, a) → BellOK env b) ∧ CalledS env p ∧ CalledS env q
  | Nomm.n3 p => CalledS env p
  | Nomm.n4 p => CalledS env p
  | Nomm.n5 p q => CalledS env p ∧ CalledS env q
  | Nomm.n6 p q r => CalledS env p ∧ CalledS env q ∧ CalledS env r
  | Nomm.n7 p q => CalledS env p ∧ CalledS env q
  | Nomm.n10 _ v q => CalledS env v ∧ CalledS env q
  | Nomm.n11s _ q _ => CalledS env q
  | Nomm.n11d _ h q _ => CalledS env h ∧ CalledS env q
  | Nomm.n12 p q => CalledS env p ∧ CalledS env q
  | Nomm.mean p b q _ k => MeanOK env b k ∧ CalledS env p ∧ CalledS env q

/-- **(S-STATIC) from (S-CALLED) and (SOUND-COD) at depth 3.** -/
theorem shOK_of {env : ShapeEnv} : ∀ (nm : Nomm), CalledS env nm → SndD env.cod 3 nm → ShOK env nm
  | Nomm.cons p q, hc, hd =>
    ⟨shOK_of p hc.1 (hd.sub (·.1) (fun _ hb => List.mem_append_left _ hb)),
      shOK_of q hc.2 (hd.sub (·.2) (fun _ hb => List.mem_append_right _ hb))⟩
  | Nomm.n0 _, _, _ => trivial
  | Nomm.n1 _, _, _ => trivial
  | Nomm.n2 p q Option.none, hc, hd =>
    ⟨(fun _ _ _ e => nomatch e), shOK_of p hc.2.1 (hd.sub (·.1) (fun _ hb => List.mem_append_left _ hb)),
      shOK_of q hc.2.2 (hd.sub (·.2) (fun _ hb => List.mem_append_right _ hb))⟩
  | Nomm.n2 p q (some (b, k, a)), hc, hd =>
    have hp : SndD env.cod 3 p :=
      hd.sub (·.1) (fun _ hb => List.mem_cons_of_mem _ (List.mem_append_left _ hb))
    have hq : SndD env.cod 3 q :=
      hd.sub (·.2) (fun _ hb => List.mem_cons_of_mem _ (List.mem_append_right _ hb))
    ⟨fun b' k' a' e => hc.1 b' k' a' e, shOK_of p hc.2.1 hp, shOK_of q hc.2.2 hq⟩
  | Nomm.n3 p, hc, hd => shOK_of p hc (hd.sub (fun h => h) (fun _ hb => hb))
  | Nomm.n4 p, hc, hd => shOK_of p hc (hd.sub (fun h => h) (fun _ hb => hb))
  | Nomm.n5 p q, hc, hd =>
    ⟨shOK_of p hc.1 (hd.sub (·.1) (fun _ hb => List.mem_append_left _ hb)),
      shOK_of q hc.2 (hd.sub (·.2) (fun _ hb => List.mem_append_right _ hb))⟩
  | Nomm.n6 p q r, hc, hd =>
    ⟨shOK_of p hc.1 (hd.sub (·.1) (fun _ hb => List.mem_append_left _ hb)),
      shOK_of q hc.2.1 (hd.sub (·.2.1) (fun _ hb => List.mem_append_right _ (List.mem_append_left _ hb))),
      shOK_of r hc.2.2 (hd.sub (·.2.2) (fun _ hb => List.mem_append_right _ (List.mem_append_right _ hb)))⟩
  | Nomm.n7 p q, hc, hd =>
    have hp : SndD env.cod 3 p := hd.sub (·.1) (fun _ hb => List.mem_append_left _ hb)
    ⟨shOK_of p hc.1 hp, shOK_of q hc.2 (hd.sub (·.2) (fun _ hb => List.mem_append_right _ hb))⟩
  | Nomm.n10 _ v q, hc, hd =>
    ⟨hd.1.1, shOK_of v hc.1 (hd.sub (·.2.1) (fun _ hb => List.mem_append_left _ hb)),
      shOK_of q hc.2 (hd.sub (·.2.2) (fun _ hb => List.mem_append_right _ hb))⟩
  | Nomm.n11s _ q _, hc, hd =>
    have hq : SndD env.cod 3 q := hd.sub (fun h => h) (fun _ hb => hb)
    ⟨sndS_of hq, shOK_of q hc hq⟩
  | Nomm.n11d _ h q _, hc, hd =>
    have hq : SndD env.cod 3 q := hd.sub (·.2) (fun _ hb => List.mem_append_right _ hb)
    ⟨sndS_of hq, shOK_of h hc.1 (hd.sub (·.1) (fun _ hb => List.mem_append_left _ hb)), shOK_of q hc.2 hq⟩
  | Nomm.n12 p q, hc, hd =>
    ⟨shOK_of p hc.1 (hd.sub (·.1) (fun _ hb => List.mem_append_left _ hb)),
      shOK_of q hc.2 (hd.sub (·.2) (fun _ hb => List.mem_append_right _ hb))⟩
  | Nomm.mean p _ q _ _, hc, hd =>
    have hp : SndD env.cod 3 p := hd.sub (·.1) (fun _ hb => List.mem_append_left _ hb)
    have hq : SndD env.cod 3 q := hd.sub (·.2) (fun _ hb => List.mem_append_right _ hb)
    ⟨hc.1, sndS_of hp, sndS_of hq, shOK_of p hc.2.1 hp, shOK_of q hc.2.2 hq⟩

/-- **`member` in a sweep returns**, from the statics: (S-CALLED), (SOUND-COD) at depth 3, a bell whose sock is not
`%void`, a previous shape that is strictly normal. -/
theorem memberSweep_ret' {senv : ShapeEnv} {b : Bell} {nm : Nomm} (must keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (hb : b.less ≠ Sock.void) (hc : CalledS senv nm) (hd : SndD senv.cod 3 nm)
    (hprev : ∀ p, prev = some p → SNormO p) :
    ∃ o, memberSweep senv b nm hel fre must keep was prev topB = some o :=
  memberSweep_ret must keep was prev topB hb (shOK_of nm hc hd) hprev

end Formalization.SkaModel.Total
