import lemmas.Link.Walk
import lemmas.Run.Model.Ska.FuelSame

/-!
# Link generator: (FUEL-SAME) at the sites where the check drops a formula (track PIL, run three)

`Annot` drops a formula that `+mink` evaluates at `fold` (the whole formula), `six0`, `six1` (the test),
`memo` (the clue), `inline` (the formula of the formula).  The premise (FUEL-SAME) of track FIN
(`lemmas/Run/Model/Ska/FuelSame.lean`) asks that `+mink` spends the same fuel on the dropped formula on
every subject of the set.  This file proves it from what `chk` checks at each of its six sites.

The total evaluation `ev` walks ONE path of `+mink` on every subject of its knowledge: a `%6` passes only
when its test's knowledge is the atom 0 or 1, a `%2` / `%9` only when the formula called is one noun of the
store, `%0`, `%4`, `%10` only by the definite reads.  So `ev_fuelSame`: what `ev` accepts is `FuelSame` on
the subjects of the knowledge, each read in the store extended by the parts of some subject (`DenV`: the set
the walk's `Annot` is over, `chk_annot`).

The sites (lines of `lemmas/Link/Check.lean` at the head `3a0ebd56`, before `chk` and its products moved
to `lemmas/Link/Walk.lean`; the cases of `chk_annot` by name):
* 1045 `fold`: `chk_fold_fuel`, the whole formula;
* 1152 `six0`, 1168 `six1`: `chk_six0_fuel`, `chk_six1_fuel`, the test;
* 1425 `memo`: `chk_memo_fuel`, the clue;
* 1223 (`n9d`: the formula of the formula `[0 ax]` as a `fold`) and 1312 (`n9inl`: the same as `inline`): the
  dropped formula is `slot ax` on the products of the core's formula, and that is `FuelSame.slot` of track
  FIN on any set (`n9_slot_fuel` names it).

Three steps that `ev` takes and FIN's file does not have are here: `FuelSame.twoK` (a `%2` whose formula
is one noun), `FuelSame.nineK` (a `%9` whose arm is one noun), `FuelSame.ten`.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- A subject within the knowledge, read in the store extended by the parts of some subject. -/
def DenV (st : Store) (base : Nat) (k : K) (x : Noun) : Prop :=
  ∃ x0 c0, den (st.withVars base x0 c0) k x

section Steps

variable {lib : Lib} {gul : Noun} {P : Noun → Prop}

private theorem tb_ret {x : Option Tone} {k : Noun → Option Tone} {r : Tone} (h : tbind x k = some r) :
    ∃ rx, x = some rx := by
  cases x with
  | none => cases h
  | some rx => exact ⟨rx, rfl⟩

private theorem tb_mk {x : Option Tone} {k : Noun → Option Tone} {rx : Tone} (hx : x = some rx)
    (hk : ∀ p, rx = Tone.zero p → ∃ r, k p = some r) : ∃ r, tbind x k = some r := by
  subst hx
  cases rx with
  | zero p => exact hk p rfl
  | one p => exact ⟨_, rfl⟩
  | two tr => exact ⟨_, rfl⟩

theorem minkF_at_nine (n : Nat) (t : Trace) (s c : Noun) (ax : Nat) :
    minkF lib gul (n + 1) t s (n3 (A 9) (A ax) c)
      = tbind (minkF lib gul n t s c) fun core =>
          match slot? ax core with
          | none => some (Tone.two t)
          | some arm => minkF lib gul n t core arm := rfl

theorem minkF_at_ten (n : Nat) (t : Trace) (s v tgt : Noun) (ax : Nat) :
    minkF lib gul (n + 1) t s (n3 (A 10) (n2 (A ax) v) tgt)
      = if ax = 0 then some (Tone.two t) else
        tbind (minkF lib gul n t s tgt) fun tg =>
          tbind (minkF lib gul n t s v) fun x =>
            match edit? ax x tg with
            | none => some (Tone.two t)
            | some r => some (Tone.zero r) := rfl

/-- A `%2` whose formula part returns the one noun `g` on every subject of `P`. -/
theorem FuelSame.twoK {b c g : Noun} (hzb : RetsOn lib P b) (hb : FuelSame lib P b)
    (hzc : RetsOn lib P c) (hc : FuelSame lib P c)
    (hg : ∀ x gul v, P x → Mink lib gul [] x c (Tone.zero v) → v = g)
    (h3 : FuelSame lib (fun z => ∃ x gul, P x ∧ Mink lib gul [] x b (Tone.zero z)) g) :
    FuelSame lib P (n3 (A 2) b c) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_two] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨v, hv, -⟩ := hzb.zero px ha
    rw [hv] at hx
    obtain ⟨rc, hc'⟩ := tb_ret (show tbind (minkF lib gul j [] x c) _ = some r from hx)
    obtain ⟨w, hw, -⟩ := hzc.zero px hc'
    rw [hw] at hx
    have ew : w = g := hg x gul w px ⟨j, hw⟩
    rw [ew] at hx
    have hx' : minkF lib gul j [] v g = some r := hx
    obtain ⟨ra', ha'⟩ := hb gul x y j _ px py ha
    obtain ⟨rc', hc''⟩ := hc gul x y j _ px py hc'
    refine tb_mk ha' fun p hp => ?_
    subst hp
    refine tb_mk hc'' fun q hq => ?_
    subst hq
    have eq : q = g := hg y gul q py ⟨j, hc''⟩
    rw [eq]
    exact h3 gul v p j r ⟨x, gul, px, j, hv⟩ ⟨y, gul, py, j, ha'⟩ hx'

/-- A `%9` whose arm is the one noun `g` in every product of the core's formula. -/
theorem FuelSame.nineK {c g : Noun} (ax : Nat) (hz : RetsOn lib P c) (h1 : FuelSame lib P c)
    (hg : ∀ x gul core, P x → Mink lib gul [] x c (Tone.zero core) → slot? ax core = some g)
    (h3 : FuelSame lib (fun z => ∃ x gul, P x ∧ Mink lib gul [] x c (Tone.zero z)) g) :
    FuelSame lib P (n3 (A 9) (A ax) c) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_nine] at hx ⊢
    obtain ⟨ra, ha⟩ := tb_ret hx
    obtain ⟨v, hv, -⟩ := hz.zero px ha
    rw [hv] at hx
    have hx' : (match slot? ax v with
        | none => some (Tone.two [])
        | some arm => minkF lib gul j [] v arm) = some r := hx
    rw [hg x gul v px ⟨j, hv⟩] at hx'
    obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
    refine tb_mk ha' fun p hp => ?_
    subst hp
    show ∃ r, (match slot? ax p with
        | none => some (Tone.two [])
        | some arm => minkF lib gul j [] p arm) = some r
    rw [hg y gul p py ⟨j, ha'⟩]
    exact h3 gul v p j r ⟨x, gul, px, j, hv⟩ ⟨y, gul, py, j, ha'⟩ hx'

/-- `%10`: the target, then the value. -/
theorem FuelSame.ten {v tgt : Noun} (ax : Nat) (hz : RetsOn lib P tgt) (h1 : FuelSame lib P tgt)
    (h2 : FuelSame lib P v) : FuelSame lib P (n3 (A 10) (n2 (A ax) v) tgt) := by
  intro gul x y j r px py hx
  cases j with
  | zero => cases hx
  | succ j =>
    rw [minkF_at_ten] at hx ⊢
    by_cases h0 : ax = 0
    · rw [if_pos h0]; exact ⟨_, rfl⟩
    · rw [if_neg h0] at hx ⊢
      obtain ⟨ra, ha⟩ := tb_ret hx
      obtain ⟨w, hw, -⟩ := hz.zero px ha
      rw [hw] at hx
      obtain ⟨rb, hb⟩ := tb_ret (show tbind (minkF lib gul j [] x v) _ = some r from hx)
      obtain ⟨ra', ha'⟩ := h1 gul x y j _ px py ha
      obtain ⟨rb', hb'⟩ := h2 gul x y j _ px py hb
      refine tb_mk ha' fun p _ => tb_mk hb' fun q _ => ?_
      cases edit? ax q p with
      | none => exact ⟨_, rfl⟩
      | some e => exact ⟨_, rfl⟩

end Steps

section Ev

variable (lib : Lib) {st : Store} (hS : st.OK) {base : Nat} (hB : st.Below base)

theorem withVars_kids_lt {x : Noun} {c i : Nat} {p : Ref × Ref}
    (h : (st.withVars base x c).kids i = some p) : i < base := by
  have h' : (bif Nat.blt i base then st.kids i else none) = some p := h
  cases hb : Nat.blt i base with
  | false => rw [hb] at h'; cases h'
  | true => exact (Nat.blt_eq).mp hb

/-- A formula that `ev` walks under a knowledge with a subject is a noun of the store proper. -/
theorem ev_ref_lt {x1 : Noun} {c1 n g : Nat} {k r : K}
    (h : ev (st.withVars base x1 c1) n k (.r g) = some r) : k = K.void ∨ g < base := by
  cases n with
  | zero => cases h
  | succ n =>
    unfold ev at h
    split at h
    · exact Or.inl rfl
    · right
      cases hc : (st.withVars base x1 c1).kids g with
      | none =>
        have : (st.withVars base x1 c1).cell? (.r g) = none := hc
        rw [this] at h
        cases h
      | some p => exact withVars_kids_lt hc

include hS hB

/-- The total evaluation on one store, read on the store of any subject: the formula returns there. -/
theorem ev_tot {x1 : Noun} {c1 n : Nat} {k r : K} {f : Ref}
    (h : ev (st.withVars base x1 c1) n k f = some r) (hf : f.lt base = true) (x0 : Noun) (c0 : Nat) {x : Noun}
    (hx : den (st.withVars base x0 c0) k x) (gul : Noun) :
    ∃ y, Mink lib gul [] x ((st.withVars base x1 c1).val f) (Tone.zero y) ∧ den (st.withVars base x0 c0) r y := by
  obtain ⟨y, m, hy⟩ := tot_mink (evW hS hB lib h) hx gul
  rw [withVars_val_lt hf] at m ⊢
  exact ⟨y, m, hy⟩

theorem ev_rets {x1 : Noun} {c1 n : Nat} {k r : K} {f : Ref}
    (h : ev (st.withVars base x1 c1) n k f = some r) (hf : f.lt base = true) :
    RetsOn lib (DenV st base k) ((st.withVars base x1 c1).val f) := by
  rintro x gul ⟨x0, c0, hx⟩
  obtain ⟨y, m, _⟩ := ev_tot lib hS hB h hf x0 c0 hx gul
  exact ⟨y, m⟩

theorem ev_prods {x1 : Noun} {c1 n : Nat} {k r : K} {f : Ref}
    (h : ev (st.withVars base x1 c1) n k f = some r) (hf : f.lt base = true) {x gul z : Noun}
    (px : DenV st base k x) (m : Mink lib gul [] x ((st.withVars base x1 c1).val f) (Tone.zero z)) :
    DenV st base r z := by
  obtain ⟨x0, c0, hx⟩ := px
  obtain ⟨y, m', hy⟩ := ev_tot lib hS hB h hf x0 c0 hx gul
  cases Mink.det m m'
  exact ⟨x0, c0, hy⟩

omit hS hB in
/-- No subject: a knowledge that the walk reached with the product `void`. -/
theorem fuelSame_void {k : K} {g : Noun} (h : ∀ x, DenV st base k x → False) : FuelSame lib (DenV st base k) g :=
  fun _ x _ _ _ px _ _ => (h x px).elim

theorem evOp_fuelSame {x1 : Noun} {c1 : Nat} (n : Nat)
    (ih : ∀ (k : K) (f : Ref) (r : K), ev (st.withVars base x1 c1) n k f = some r →
      FuelSame lib (DenV st base k) ((st.withVars base x1 c1).val f))
    (k : K) (op : Nat) (t : Ref) (r : K) (ht : t.lt base = true)
    (h : evOp (st.withVars base x1 c1) (ev (st.withVars base x1 c1) n) k op t = some r) :
    FuelSame lib (DenV st base k) (C (A op) ((st.withVars base x1 c1).val t)) := by
  have hV := withVars_ok hS hB x1 c1
  unfold evOp at h
  split at h
  · -- 0
    split at h
    · rename_i ax
      exact FuelSame.slot ax
    · cases h
  · -- 1
    exact FuelSame.quote _
  · -- 2
    obtain ⟨⟨b, c⟩, hbc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, hSv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
    have l := cell?_lt hB hbc
    rw [Store.cell?_sound hV hbc]
    split at h
    · rename_i g
      refine FuelSame.twoK (ev_rets lib hS hB hSv l.1) (ih _ _ _ hSv) (ev_rets lib hS hB hG l.2) (ih _ _ _ hG) ?_
        ((ih _ _ _ h).mono fun z hz => ?_)
      · rintro x gul v ⟨x0, c0, hx⟩ m
        obtain ⟨s', _, hs'⟩ := ev_tot lib hS hB hSv l.1 x0 c0 hx gul
        obtain ⟨v', m', hv'⟩ := ev_tot lib hS hB hG l.2 x0 c0 hx gul
        cases Mink.det m m'
        rcases ev_ref_lt h with e | hg
        · subst e; exact hs'.elim
        · have e : v = (st.withVars base x0 c0).env g := hv'
          rw [e]
          show (st.withVars base x0 c0).env g = (st.withVars base x1 c1).env g
          rw [withVars_env_lt hg, withVars_env_lt hg]
      · obtain ⟨x, gul, px, m⟩ := hz
        exact ev_prods lib hS hB hSv l.1 px m
    · refine fuelSame_void lib ?_
      rintro x ⟨x0, c0, hx⟩
      obtain ⟨v', _, hv'⟩ := ev_tot lib hS hB hG l.2 x0 c0 hx (A 0)
      exact hv'
    · cases h
  · -- 3
    obtain ⟨r', h1, h⟩ := Option.bind_eq_some_iff.mp h
    exact FuelSame.three (ih _ _ _ h1)
  · -- 4
    obtain ⟨r', h1, h⟩ := Option.bind_eq_some_iff.mp h
    exact FuelSame.four (ih _ _ _ h1)
  · -- 5
    obtain ⟨⟨b, c⟩, hbc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, h⟩ := Option.bind_eq_some_iff.mp h
    have l := cell?_lt hB hbc
    rw [Store.cell?_sound hV hbc]
    exact FuelSame.five (ev_rets lib hS hB ha l.1) (ih _ _ _ ha) (ih _ _ _ hb)
  · -- 6
    obtain ⟨⟨b, cd'⟩, hbcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c, d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨cv, hc, h⟩ := Option.bind_eq_some_iff.mp h
    have l := cell?_lt hB hbcd
    rw [Store.cell?_sound hV hbcd, Store.cell?_sound hV hcd]
    split at h
    · refine FuelSame.six0 _ ?_ (ih _ _ _ hc) (ih _ _ _ h)
      rintro x gul ⟨x0, c0, hx⟩
      obtain ⟨y, m, hy⟩ := ev_tot lib hS hB hc l.1 x0 c0 hx gul
      cases hy
      exact m
    · refine FuelSame.six1 _ ?_ (ih _ _ _ hc) (ih _ _ _ h)
      rintro x gul ⟨x0, c0, hx⟩
      obtain ⟨y, m, hy⟩ := ev_tot lib hS hB hc l.1 x0 c0 hx gul
      cases hy
      exact m
    · refine fuelSame_void lib ?_
      rintro x ⟨x0, c0, hx⟩
      obtain ⟨y, _, hy⟩ := ev_tot lib hS hB hc l.1 x0 c0 hx (A 0)
      exact hy
    · cases h
  · -- 7
    obtain ⟨⟨b, c⟩, hbc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, hSv, h⟩ := Option.bind_eq_some_iff.mp h
    have l := cell?_lt hB hbc
    rw [Store.cell?_sound hV hbc]
    refine FuelSame.seven (ev_rets lib hS hB hSv l.1) (ih _ _ _ hSv) ((ih _ _ _ h).mono fun z hz => ?_)
    obtain ⟨x, gul, px, m⟩ := hz
    exact ev_prods lib hS hB hSv l.1 px m
  · -- 8
    obtain ⟨⟨b, c⟩, hbc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S, hSv, h⟩ := Option.bind_eq_some_iff.mp h
    have l := cell?_lt hB hbc
    rw [Store.cell?_sound hV hbc]
    refine FuelSame.eight (ev_rets lib hS hB hSv l.1) (ih _ _ _ hSv) ((ih _ _ _ h).mono fun z hz => ?_)
    obtain ⟨x, y, gul, ⟨x0, c0, hx⟩, m, e⟩ := hz
    obtain ⟨y', m', hy'⟩ := ev_tot lib hS hB hSv l.1 x0 c0 hx gul
    cases Mink.det m m'
    subst e
    exact ⟨x0, c0, den_mkCell hy' hx⟩
  · -- 9
    obtain ⟨⟨a, c⟩, hac, h⟩ := Option.bind_eq_some_iff.mp h
    have l := cell?_lt hB hac
    rw [Store.cell?_sound hV hac]
    split at h
    · rename_i ax hax
      simp only at hax
      subst hax
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨S, hSv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i g
        refine FuelSame.nineK ax (ev_rets lib hS hB hSv l.2) (ih _ _ _ hSv) ?_ ((ih _ _ _ h).mono fun z hz => ?_)
        · rintro x gul core ⟨x0, c0, hx⟩ m
          obtain ⟨core', m', hcore⟩ := ev_tot lib hS hB hSv l.2 x0 c0 hx gul
          cases Mink.det m m'
          obtain ⟨arm, harm, hg'⟩ := slotW hS hB hp hG hcore
          rcases ev_ref_lt h with e | hg
          · subst e; exact hcore.elim
          · have e : arm = (st.withVars base x0 c0).env g := hg'
            rw [harm, e]
            show some ((st.withVars base x0 c0).env g) = some ((st.withVars base x1 c1).env g)
            rw [withVars_env_lt hg, withVars_env_lt hg]
        · obtain ⟨x, gul, px, m⟩ := hz
          exact ev_prods lib hS hB hSv l.2 px m
      · refine fuelSame_void lib ?_
        rintro x ⟨x0, c0, hx⟩
        obtain ⟨core', _, hcore⟩ := ev_tot lib hS hB hSv l.2 x0 c0 hx (A 0)
        obtain ⟨arm, _, hg'⟩ := slotW hS hB hp hG hcore
        exact hg'
      · cases h
    · cases h
  · -- 10
    obtain ⟨⟨av1, tg⟩, hat, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a, v⟩, hav, h⟩ := Option.bind_eq_some_iff.mp h
    have l := cell?_lt hB hat
    rw [Store.cell?_sound hV hat, Store.cell?_sound hV hav]
    split at h
    · rename_i ax hax
      simp only at hax
      subst hax
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨V, hV', h⟩ := Option.bind_eq_some_iff.mp h
      exact FuelSame.ten ax (ev_rets lib hS hB hT l.2) (ih _ _ _ hT) (ih _ _ _ hV')
    · cases h
  · -- 11
    obtain ⟨⟨hint, nx⟩, hhn, h⟩ := Option.bind_eq_some_iff.mp h
    have l := cell?_lt hB hhn
    rw [Store.cell?_sound hV hhn]
    split at h
    · rename_i tag htag
      simp only at htag
      subst htag
      exact FuelSame.hintS tag (ih _ _ _ h)
    · rename_i i hi
      simp only at hi
      subst hi
      obtain ⟨⟨tg, clue⟩, htc, h⟩ := Option.bind_eq_some_iff.mp h
      have l2 := cell?_lt hB (show (st.withVars base x1 c1).cell? (.r i) = some (tg, clue) from htc)
      split at h
      · rename_i tag htag
        simp only at htag
        subst htag
        obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
        show FuelSame lib (DenV st base k) (C (A 11) (C ((st.withVars base x1 c1).env i) _))
        rw [hV.1 i _ _ htc]
        exact FuelSame.hintD tag (ev_rets lib hS hB hcv l2.2) (ih _ _ _ hcv) (ih _ _ _ h)
      · cases h
  · cases h

/-- **What `ev` accepts is (FUEL-SAME)**: on the subjects of the knowledge, each read in the store extended
by the parts of some subject, `+mink` on the formula returns at the same fuels. -/
theorem ev_fuelSame {x1 : Noun} {c1 : Nat} : ∀ (n : Nat) (k : K) (f : Ref) (r : K),
    ev (st.withVars base x1 c1) n k f = some r →
      FuelSame lib (DenV st base k) ((st.withVars base x1 c1).val f) := by
  have hV := withVars_ok hS hB x1 c1
  intro n
  induction n with
  | zero => intro k f r h; cases h
  | succ n ih =>
    intro k f r h
    unfold ev at h
    split at h
    · exact fuelSame_void lib (fun x ⟨_, _, hx⟩ => hx)
    · split at h
      · cases h
      · rename_i i t hc
        obtain ⟨⟨kd1, kd2⟩, hkd, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
        have l := cell?_lt hB hc
        have F1 := ih _ _ _ ha
        have R1 := ev_rets lib hS hB ha l.1
        rw [Store.cell?_sound hV hc]
        have e : (st.withVars base x1 c1).val (.r i) = C ((st.withVars base x1 c1).val kd1)
            ((st.withVars base x1 c1).val kd2) := hV.1 i _ _ hkd
        rw [e] at F1 R1 ⊢
        exact FuelSame.cons R1 F1 (ih _ _ _ hb)
      · rename_i op t hc
        have l := cell?_lt hB hc
        rw [Store.cell?_sound hV hc]
        exact evOp_fuelSame lib hS hB n ih k op t r l.2 h

/-! ## The six sites of `chk` -/

variable {tab : Tr Row} {n : Nat}

/-- **Site `fold`** (`Annot.fold`): the whole formula is dropped. -/
theorem chk_fold_fuel {v : Ref} {k r : K} {f : Ref}
    (h : chk (st.withVars base (A 0) 0) tab n base (.fold v) k f = some r) (hf : f.lt base = true)
    {P : Noun → Prop} (hP : ∀ x, P x → ∃ x0 c0, den (st.withVars base x0 c0) k x) :
    FuelSame lib P (st.val f) := by
  simp only [chk] at h
  obtain ⟨r', hv, h⟩ := Option.bind_eq_some_iff.mp h
  have F := ev_fuelSame lib hS hB _ _ _ _ hv
  rw [withVars_val_lt hf] at F
  exact F.mono hP

/-- **Site `six0`** (`Annot.six0`): the formula is `[6 b c d]` and the test `b` is dropped. -/
theorem chk_six0_fuel {c : Cert} {k r : K} {f : Ref}
    (h : chk (st.withVars base (A 0) 0) tab n base (.six0 c) k f = some r) (hf : f.lt base = true)
    {P : Noun → Prop} (hP : ∀ x, P x → ∃ x0 c0, den (st.withVars base x0 c0) k x) :
    ∃ b c' d, st.val f = n4 (A 6) b c' d ∧ FuelSame lib P b := by
  simp only [chk] at h
  obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c', d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
  obtain ⟨e2, l3, l4⟩ := cell_at hS hB l2 hcd
  have F := ev_fuelSame lib hS hB _ _ _ _ hcv
  rw [withVars_val_lt l1] at F
  exact ⟨st.val b, st.val c', st.val d, by rw [e, e2], F.mono hP⟩

/-- **Site `six1`** (`Annot.six1`): the formula is `[6 b c d]` and the test `b` is dropped. -/
theorem chk_six1_fuel {c : Cert} {k r : K} {f : Ref}
    (h : chk (st.withVars base (A 0) 0) tab n base (.six1 c) k f = some r) (hf : f.lt base = true)
    {P : Noun → Prop} (hP : ∀ x, P x → ∃ x0 c0, den (st.withVars base x0 c0) k x) :
    ∃ b c' d, st.val f = n4 (A 6) b c' d ∧ FuelSame lib P b := by
  simp only [chk] at h
  obtain ⟨⟨b, cd⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c', d⟩, hcd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
  obtain ⟨e2, l3, l4⟩ := cell_at hS hB l2 hcd
  have F := ev_fuelSame lib hS hB _ _ _ _ hcv
  rw [withVars_val_lt l1] at F
  exact ⟨st.val b, st.val c', st.val d, by rw [e, e2], F.mono hP⟩

/-- **Site `memo`** (`Annot.memo`): the formula is `[11 [%memo h] body]` and the clue `h` is dropped. -/
theorem chk_memo_fuel {j : Nat} {key : Option Ref} {body : Ref} {k r : K} {f : Ref}
    (h : chk (st.withVars base (A 0) 0) tab n base (.memo j key body) k f = some r) (hf : f.lt base = true)
    {P : Noun → Prop} (hP : ∀ x, P x → ∃ x0 c0, den (st.withVars base x0 c0) k x) :
    ∃ hh, st.val f = n3 (A 11) (C (A Tag.memo) hh) (st.val body) ∧ FuelSame lib P hh := by
  simp only [chk] at h
  obtain ⟨⟨hint, nx⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨tg, clue⟩, htc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨row, hrow, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hg, h⟩ := gd_some h
  obtain ⟨cv, hcv, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Bool.and_eq_true] at hg
  have := Ref.beq_eq hg.1.1.1
  subst this
  have := Ref.beq_eq hg.1.1.2
  subst this
  obtain ⟨e, l1, l2⟩ := arg2_at hS hB hf hc
  obtain ⟨e2, l3, l4⟩ := cell_at hS hB l1 htc
  have F := ev_fuelSame lib hS hB _ _ _ _ hcv
  rw [withVars_val_lt l4] at F
  exact ⟨st.val clue, by rw [e, e2]; rfl, F.mono hP⟩

omit hS hB in
/-- **Sites `n9d` and `n9inl`** (`Annot.fold` under `Annot.direct`, and `Annot.inline`): the formula of the
formula of `[9 ax c]` is `[0 ax]`, read on the products of `c`: one step on any set. -/
theorem n9_slot_fuel (Q : Noun → Prop) (ax : Nat) : FuelSame lib Q (slot ax) := FuelSame.slot ax

end Ev

#print axioms FuelSame.twoK
#print axioms FuelSame.nineK
#print axioms FuelSame.ten
#print axioms ev_fuelSame
#print axioms chk_fold_fuel
#print axioms chk_six0_fuel
#print axioms chk_six1_fuel
#print axioms chk_memo_fuel
#print axioms n9_slot_fuel

end Link
end Formalization
