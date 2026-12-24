import lemmas.Total.ColPes

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+msg-need-ord-kept` and `+meet-sure` only go down (track TOT, run thirteen, tasks 2 and 3)

`member` of `+compile-scc-in` in a sweep joins the shape it finds with the shape of the sweep before
(`+msg-need-ord-kept`, Hoon line 7652; model `msgOrdKept`), and, when no shape of the SCC moved since the member's
last compile, meets what the member reads first thing with what was found before (`+meet-sure`, Hoon line 8065; model
`meetSure`).  This file has what the sweep loop needs of the two arms (both Claude-written; the claims are OURS):

* **task 2**, `msgOrdKept_noLax`: `+msg-need-ord-kept` of two shapes with no `%lax` has no `%lax` (the premise
  "`prev` has no `%lax`" of `memberSweep_ret'` is kept from sweep to sweep);
* `msgOrdKept_norm`: of two strictly normal shapes it is strictly normal (`SNormO`: no `%lax`, no cell and no `%both`
  of two `%none`);
* **(i) a shape only loses parts**, `msgOrdKept_down`: with `shMu less n` (the measure of the shape `n` of a bell
  whose sock has the cape `less`), the joined shape is the old one or its measure is strictly smaller.  The measure:
  `%this` 0; a `%both` 1 more than its halves; a cell 2 more than its halves; `%none` 1 where `less` is not a cell
  and, where it is, 3 more than `%none` on its halves (`capeNone`): `%none` under a cell of the cape is above every
  shape that `+msg-need-ord` makes of it there, and it makes a cell only where the cape has one.  The order is that
  of the natural numbers, so it is well founded;
* **(ii) what is read first thing only shrinks**, `meetSure_down`: with `suNu` (`%none` 0, `%this` 1, a cell 2 more
  than its halves, a `%both` or a `%lax` 3 more), `meetSure a b` is `b` or its measure is strictly smaller.

Rows (executed on the REAL arms before the proofs, `total/sw/check2.py`, sum `total/sw/sum-sw3.txt`): KEPT 82,800
triples, MEET 1,521 pairs, 0 false.

The case analysis of `msgOrdKept` is made once (`Kept`, `msgOrdKept_kept`); the three facts are inductions on it. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## The cases of `+msg-need-ord-kept` -/

/-- **The cases of `msgOrdKept`** as a relation: `Kept less new old np`. -/
inductive Kept : Cape → NeedOrd → NeedOrd → NeedOrd → Prop
  | same (less : Cape) (n : NeedOrd) : Kept less n n n
  | this (less : Cape) (n : NeedOrd) : Kept less n NeedOrd.this NeedOrd.this
  | noneR (less : Cape) (n : NeedOrd) : Kept less n NeedOrd.none (msgOrd n NeedOrd.none less)
  | noneL (less : Cape) (o : NeedOrd) : CelO o → Kept less NeedOrd.none o (msgOrd NeedOrd.none o less)
  | thisL (less : Cape) (o : NeedOrd) : CelO o → Kept less NeedOrd.this o (msgOrd NeedOrd.this o less)
  | bb {less : Cape} {h t h' t' a b : NeedOrd} : Kept (capeHed less) h h' a → Kept (capeTel less) t t' b →
      Kept less (NeedOrd.both h t) (NeedOrd.both h' t') (NeedOrd.both a b)
  | bp {less : Cape} {h t h' t' a b : NeedOrd} : Kept (capeHed less) h h' a → Kept (capeTel less) t t' b →
      Kept less (NeedOrd.both h t) (NeedOrd.pair h' t') (NeedOrd.both a b)
  | pb {less : Cape} {h t h' t' a b : NeedOrd} : Kept (capeHed less) h h' a → Kept (capeTel less) t t' b →
      Kept less (NeedOrd.pair h t) (NeedOrd.both h' t') (NeedOrd.both a b)
  | pp {less : Cape} {h t h' t' a b : NeedOrd} : Kept (capeHed less) h h' a → Kept (capeTel less) t t' b →
      Kept less (NeedOrd.pair h t) (NeedOrd.pair h' t') (consOrd a b)

theorem bind_map_some {α β γ : Type} {x : Option α} {y : Option β} {f : α → β → γ} {r : γ}
    (h : (x.bind fun a => y.map fun b => f a b) = some r) : ∃ a b, x = some a ∧ y = some b ∧ r = f a b := by
  cases x with
  | none => cases h
  | some a =>
    cases y with
    | none => cases h
    | some b => cases h; exact ⟨a, b, rfl, rfl, rfl⟩

/-- Every answer of `msgOrdKept` is one of the cases. -/
theorem msgOrdKept_kept : ∀ (new old : NeedOrd) (less : Cape) (np : NeedOrd),
    msgOrdKept new old less = some np → Kept less new old np := by
  intro new
  induction new with
  | none =>
    intro old less np hk
    by_cases e : NeedOrd.none = old
    · subst e; rw [msgOrdKept.eq_def, if_pos rfl] at hk; cases hk; exact Kept.same _ _
    · rw [msgOrdKept.eq_def, if_neg e] at hk
      cases old with
      | none => exact absurd rfl e
      | this => cases hk; exact Kept.this _ _
      | lax a b => cases hk
      | pair p q => cases hk; exact Kept.noneL _ _ trivial
      | both p q => cases hk; exact Kept.noneL _ _ trivial
  | this =>
    intro old less np hk
    by_cases e : NeedOrd.this = old
    · subst e; rw [msgOrdKept.eq_def, if_pos rfl] at hk; cases hk; exact Kept.same _ _
    · rw [msgOrdKept.eq_def, if_neg e] at hk
      cases old with
      | this => exact absurd rfl e
      | none => cases hk; exact Kept.noneR _ _
      | lax a b => cases hk
      | pair p q => cases hk; exact Kept.thisL _ _ trivial
      | both p q => cases hk; exact Kept.thisL _ _ trivial
  | lax h t _ _ =>
    intro old less np hk
    by_cases e : NeedOrd.lax h t = old
    · subst e; rw [msgOrdKept.eq_def, if_pos rfl] at hk; cases hk; exact Kept.same _ _
    · rw [msgOrdKept.eq_def, if_neg e] at hk
      cases old <;> cases hk
  | pair h t ihh iht =>
    intro old less np hk
    by_cases e : NeedOrd.pair h t = old
    · subst e; rw [msgOrdKept.eq_def, if_pos rfl] at hk; cases hk; exact Kept.same _ _
    · rw [msgOrdKept.eq_def, if_neg e] at hk
      cases old with
      | this => cases hk; exact Kept.this _ _
      | none => cases hk; exact Kept.noneR _ _
      | lax a b => cases hk
      | pair p q =>
        obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some hk
        exact Kept.pp (ihh _ _ _ ha) (iht _ _ _ hb)
      | both p q =>
        obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some hk
        exact Kept.pb (ihh _ _ _ ha) (iht _ _ _ hb)
  | both h t ihh iht =>
    intro old less np hk
    by_cases e : NeedOrd.both h t = old
    · subst e; rw [msgOrdKept.eq_def, if_pos rfl] at hk; cases hk; exact Kept.same _ _
    · rw [msgOrdKept.eq_def, if_neg e] at hk
      cases old with
      | this => cases hk; exact Kept.this _ _
      | none => cases hk; exact Kept.noneR _ _
      | lax a b => cases hk
      | pair p q =>
        obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some hk
        exact Kept.bp (ihh _ _ _ ha) (iht _ _ _ hb)
      | both p q =>
        obtain ⟨a, b, ha, hb, rfl⟩ := bind_map_some hk
        exact Kept.bb (ihh _ _ _ ha) (iht _ _ _ hb)

/-! ## Task 2: no `%lax` is kept -/

theorem consOrd_noLax {a b : NeedOrd} (ha : NoLaxO a) (hb : NoLaxO b) : NoLaxO (consOrd a b) := by
  unfold consOrd
  split
  · trivial
  · exact ⟨ha, hb⟩

theorem msgCap_noLax {r : NeedOrd} (h : NoLaxO r) : NoLaxO (msgCap r) := by
  rcases msgCap_cases r with c | c <;> rw [c]
  · trivial
  · exact h

theorem msgNone_noLax : ∀ (d : NeedOrd) (less : Cape), NoLaxO d → NoLaxO (msgNone d less)
  | NeedOrd.none, _, _ => trivial
  | NeedOrd.this, _, _ => trivial
  | NeedOrd.lax _ _, _, hd => by simp only [NoLaxO] at hd
  | NeedOrd.pair p q, less, hd => by
    cases less with
    | cell lh lt =>
      simp only [msgNone]
      exact msgCap_noLax (consOrd_noLax (msgNone_noLax p lh hd.1) (msgNone_noLax q lt hd.2))
    | no => simp only [msgNone]; trivial
    | yes => simp only [msgNone]; trivial
  | NeedOrd.both p q, less, hd => by
    cases less with
    | cell lh lt =>
      simp only [msgNone]
      exact msgCap_noLax (show NoLaxO (NeedOrd.both _ _) from ⟨msgNone_noLax p lh hd.1, msgNone_noLax q lt hd.2⟩)
    | no => simp only [msgNone]; trivial
    | yes => simp only [msgNone]; trivial

theorem ordHed_noLax {d : NeedOrd} (hd : NoLaxO d) : NoLaxO (ordHed d) := by
  cases d with
  | none => trivial
  | this => trivial
  | lax a b => simp only [NoLaxO] at hd
  | pair p q => exact hd.1
  | both p q => exact hd.1

theorem ordTel_noLax {d : NeedOrd} (hd : NoLaxO d) : NoLaxO (ordTel d) := by
  cases d with
  | none => trivial
  | this => trivial
  | lax a b => simp only [NoLaxO] at hd
  | pair p q => exact hd.2
  | both p q => exact hd.2

theorem noLax_ite (c : Prop) [Decidable c] {x y : NeedOrd} (hx : NoLaxO x) (hy : NoLaxO y) :
    NoLaxO (if c then x else y) := by
  split <;> assumption

theorem msgOne_noLax (s d : NeedOrd) (less : Cape) (hd : NoLaxO d) : NoLaxO (msgOne s d less) := by
  cases less with
  | cell lh lt =>
    simp only [msgOne]
    apply msgCap_noLax
    have hl := msgNone_noLax _ lh (ordHed_noLax hd)
    have hr := msgNone_noLax _ lt (ordTel_noLax hd)
    exact noLax_ite _ (show NoLaxO (NeedOrd.both _ _) from ⟨hl, hr⟩) (consOrd_noLax hl hr)
  | no => simp only [msgOne]; trivial
  | yes => simp only [msgOne]; trivial

/-- `+msg-need-ord` with `[%none ~]` on the right, on a cell or a `%both`. -/
theorem msgOrd_none_r' (d : NeedOrd) (hc : CelO d) (less : Cape) :
    msgOrd d NeedOrd.none less = msgOne NeedOrd.none d less := by
  cases d with
  | pair p q => simp [msgOrd]
  | both p q => simp [msgOrd]
  | none => exact hc.elim
  | this => exact hc.elim
  | lax a b => exact hc.elim

/-- `+msg-need-ord` with `[%none ~]` on the left, on a cell or a `%both`. -/
theorem msgOrd_none_l' (d : NeedOrd) (hc : CelO d) (less : Cape) :
    msgOrd NeedOrd.none d less = msgOne NeedOrd.none d less := by
  cases d with
  | pair p q => simp [msgOrd]
  | both p q => simp [msgOrd]
  | none => exact hc.elim
  | this => exact hc.elim
  | lax a b => exact hc.elim

theorem Kept.noLax {less : Cape} {new old np : NeedOrd} (k : Kept less new old np) :
    NoLaxO new → NoLaxO old → NoLaxO np := by
  induction k with
  | same less n => intro hn _; exact hn
  | this less n => intro _ _; trivial
  | noneR less n =>
    intro hn _
    cases n with
    | none => simp [msgOrd]; trivial
    | this => simp [msgOrd]; trivial
    | lax a b => simp only [NoLaxO] at hn
    | pair p q => rw [msgOrd_none_r' (NeedOrd.pair p q) trivial]; exact msgOne_noLax _ _ _ hn
    | both p q => rw [msgOrd_none_r' (NeedOrd.both p q) trivial]; exact msgOne_noLax _ _ _ hn
  | noneL less o hc => intro _ ho; rw [msgOrd_none_l' _ hc]; exact msgOne_noLax _ _ _ ho
  | thisL less o hc => intro _ ho; rw [msgOrd_this_l _ hc]; exact msgOne_noLax _ _ _ ho
  | bb _ _ iha ihb => intro hn ho; exact ⟨iha hn.1 ho.1, ihb hn.2 ho.2⟩
  | bp _ _ iha ihb => intro hn ho; exact ⟨iha hn.1 ho.1, ihb hn.2 ho.2⟩
  | pb _ _ iha ihb => intro hn ho; exact ⟨iha hn.1 ho.1, ihb hn.2 ho.2⟩
  | pp _ _ iha ihb => intro hn ho; exact consOrd_noLax (iha hn.1 ho.1) (ihb hn.2 ho.2)

/-- **Task 2: `+msg-need-ord-kept` keeps "no `%lax`"**: the shape that `member` puts into `map-local` in a sweep
has none when the shape it finds and the previous one have none. -/
theorem msgOrdKept_noLax {new old : NeedOrd} {less : Cape} {np : NeedOrd} (hn : NoLaxO new) (ho : NoLaxO old)
    (hk : msgOrdKept new old less = some np) : NoLaxO np :=
  (msgOrdKept_kept new old less np hk).noLax hn ho

/-! ## (i) A shape only loses parts -/

/-- The measure of `[%none ~]` under a cape: 1 where the cape is not a cell, else 3 more than on its halves. -/
def capeNone : Cape → Nat
  | Cape.cell h t => capeNone h + capeNone t + 3
  | _ => 1

/-- **The measure of a shape under a cape** (the cape of the sock of the bell whose shape it is). -/
def shMu : Cape → NeedOrd → Nat
  | _, NeedOrd.this => 0
  | c, NeedOrd.none => capeNone c
  | c, NeedOrd.pair p q => shMu (capeHed c) p + shMu (capeTel c) q + 2
  | c, NeedOrd.both h t => shMu (capeHed c) h + shMu (capeTel c) t + 1
  | _, NeedOrd.lax _ _ => 0

/-- **The order of the shapes of one bell**: `x` is `y`, or its measure is strictly smaller. -/
def ShDown (c : Cape) (x y : NeedOrd) : Prop := x = y ∨ shMu c x < shMu c y

theorem ShDown.le {c : Cape} {x y : NeedOrd} (h : ShDown c x y) : shMu c x ≤ shMu c y := by
  rcases h with h | h
  · rw [h]; exact Nat.le_refl _
  · exact Nat.le_of_lt h

theorem capeNone_pos (c : Cape) : 0 < capeNone c := by
  cases c <;> simp only [capeNone] <;> omega

theorem shMu_this (c : Cape) : shMu c NeedOrd.this = 0 := by cases c <;> rfl

theorem shMu_none (c : Cape) : shMu c NeedOrd.none = capeNone c := by cases c <;> rfl

theorem shMu_pair (c : Cape) (p q : NeedOrd) :
    shMu c (NeedOrd.pair p q) = shMu (capeHed c) p + shMu (capeTel c) q + 2 := by cases c <;> rfl

theorem shMu_both (c : Cape) (p q : NeedOrd) :
    shMu c (NeedOrd.both p q) = shMu (capeHed c) p + shMu (capeTel c) q + 1 := by cases c <;> rfl

/-- A cell is below a cell part by part. -/
theorem ShDown.pair {c : Cape} {a b p q : NeedOrd} (ha : ShDown (capeHed c) a p) (hb : ShDown (capeTel c) b q) :
    ShDown c (NeedOrd.pair a b) (NeedOrd.pair p q) := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl (by rw [ha, hb])
    · refine Or.inr ?_
      rw [shMu_pair, shMu_pair, ha]; omega
  · refine Or.inr ?_
    have := hb.le
    rw [shMu_pair, shMu_pair]; omega

/-- A `%both` is below a `%both` part by part. -/
theorem ShDown.both {c : Cape} {a b p q : NeedOrd} (ha : ShDown (capeHed c) a p) (hb : ShDown (capeTel c) b q) :
    ShDown c (NeedOrd.both a b) (NeedOrd.both p q) := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl (by rw [ha, hb])
    · refine Or.inr ?_
      rw [shMu_both, shMu_both, ha]; omega
  · refine Or.inr ?_
    have := hb.le
    rw [shMu_both, shMu_both]; omega

/-- A `%both` is strictly below a cell whose parts are above its own. -/
theorem ShDown.bothPair {c : Cape} {a b p q : NeedOrd} (ha : ShDown (capeHed c) a p) (hb : ShDown (capeTel c) b q) :
    ShDown c (NeedOrd.both a b) (NeedOrd.pair p q) := by
  refine Or.inr ?_
  have := ha.le
  have := hb.le
  rw [shMu_both, shMu_pair]; omega

/-- `%this` is below every shape. -/
theorem ShDown.this (c : Cape) (y : NeedOrd) (hy : NoLaxO y) : ShDown c NeedOrd.this y := by
  cases y with
  | this => exact Or.inl rfl
  | none => exact Or.inr (by rw [shMu_this, shMu_none]; exact capeNone_pos c)
  | lax a b => simp only [NoLaxO] at hy
  | pair p q => exact Or.inr (by rw [shMu_this, shMu_pair]; omega)
  | both p q => exact Or.inr (by rw [shMu_this, shMu_both]; omega)

/-- `msgNone` of a normal shape is below the shape. -/
theorem msgNone_down : ∀ (d : NeedOrd) (c : Cape), SNormO d → ShDown c (msgNone d c) d
  | NeedOrd.none, _, _ => Or.inl rfl
  | NeedOrd.this, _, _ => Or.inl rfl
  | NeedOrd.lax _ _, _, hd => by simp only [SNormO] at hd
  | NeedOrd.pair p q, c, hd => by
    have hd' := hd
    simp only [SNormO] at hd'
    cases c with
    | cell lh lt =>
      simp only [msgNone]
      rcases msgCap_cases (consOrd (msgNone p lh) (msgNone q lt)) with e | e
      · rw [e]; exact ShDown.this _ _ (snormO_noLaxO _ hd)
      · rw [e]
        have hne : ¬ (msgNone p lh = NeedOrd.none ∧ msgNone q lt = NeedOrd.none) := fun e =>
          hd'.1 ⟨msgNone_none p lh hd'.2.1 e.1, msgNone_none q lt hd'.2.2 e.2⟩
        rw [consOrd_pair hne]
        exact ShDown.pair (msgNone_down p lh hd'.2.1) (msgNone_down q lt hd'.2.2)
    | no => simp only [msgNone]; exact ShDown.this _ _ (snormO_noLaxO _ hd)
    | yes => simp only [msgNone]; exact ShDown.this _ _ (snormO_noLaxO _ hd)
  | NeedOrd.both p q, c, hd => by
    have hd' := hd
    simp only [SNormO] at hd'
    cases c with
    | cell lh lt =>
      simp only [msgNone]
      rcases msgCap_cases (NeedOrd.both (msgNone p lh) (msgNone q lt)) with e | e
      · rw [e]; exact ShDown.this _ _ (snormO_noLaxO _ hd)
      · rw [e]
        exact ShDown.both (msgNone_down p lh hd'.2.1) (msgNone_down q lt hd'.2.2)
    | no => simp only [msgNone]; exact ShDown.this _ _ (snormO_noLaxO _ hd)
    | yes => simp only [msgNone]; exact ShDown.this _ _ (snormO_noLaxO _ hd)

/-- `msgNone` of any shape is below `[%none ~]`: under a cell of the cape `%none` is above every shape that
`+msg-need-ord` makes of it. -/
theorem msgNone_top : ∀ (d : NeedOrd) (c : Cape), ShDown c (msgNone d c) NeedOrd.none
  | NeedOrd.none, _ => Or.inl rfl
  | NeedOrd.this, c => Or.inr (by
      have e : msgNone NeedOrd.this c = NeedOrd.this := by cases c <;> rfl
      rw [e, shMu_this, shMu_none]; exact capeNone_pos c)
  | NeedOrd.lax a b, c => Or.inr (by
      have e : msgNone (NeedOrd.lax a b) c = NeedOrd.lax a b := by cases c <;> rfl
      have e2 : shMu c (NeedOrd.lax a b) = 0 := by cases c <;> rfl
      rw [e, e2, shMu_none]; exact capeNone_pos c)
  | NeedOrd.pair p q, c => by
    cases c with
    | cell lh lt =>
      simp only [msgNone]
      rcases msgCap_cases (consOrd (msgNone p lh) (msgNone q lt)) with e | e
      · rw [e]; exact Or.inr (by rw [shMu_this, shMu_none]; exact capeNone_pos _)
      · rw [e]
        by_cases hne : msgNone p lh = NeedOrd.none ∧ msgNone q lt = NeedOrd.none
        · left; unfold consOrd; rw [if_pos hne]
        · rw [consOrd_pair hne]
          have h1 := (msgNone_top p lh).le
          have h2 := (msgNone_top q lt).le
          rw [shMu_none] at h1 h2
          refine Or.inr ?_
          rw [shMu_pair, shMu_none]
          simp only [capeHed, capeTel, capeNone]
          omega
    | no => simp only [msgNone]; exact Or.inr (by rw [shMu_this, shMu_none]; exact capeNone_pos _)
    | yes => simp only [msgNone]; exact Or.inr (by rw [shMu_this, shMu_none]; exact capeNone_pos _)
  | NeedOrd.both p q, c => by
    cases c with
    | cell lh lt =>
      simp only [msgNone]
      rcases msgCap_cases (NeedOrd.both (msgNone p lh) (msgNone q lt)) with e | e
      · rw [e]; exact Or.inr (by rw [shMu_this, shMu_none]; exact capeNone_pos _)
      · rw [e]
        have h1 := (msgNone_top p lh).le
        have h2 := (msgNone_top q lt).le
        rw [shMu_none] at h1 h2
        refine Or.inr ?_
        rw [shMu_both, shMu_none]
        simp only [capeHed, capeTel, capeNone]
        omega
    | no => simp only [msgNone]; exact Or.inr (by rw [shMu_this, shMu_none]; exact capeNone_pos _)
    | yes => simp only [msgNone]; exact Or.inr (by rw [shMu_this, shMu_none]; exact capeNone_pos _)

/-- `msgOne` with `%this` on a normal cell or `%both`: normal, not `%none`, below the shape. -/
theorem msgOne_this_down (d : NeedOrd) (hc : CelO d) (hd : SNormO d) (c : Cape) :
    SNormO (msgOne NeedOrd.this d c) ∧ ShDown c (msgOne NeedOrd.this d c) d ∧
      msgOne NeedOrd.this d c ≠ NeedOrd.none := by
  have key : ∀ p q : NeedOrd, ¬ (p = NeedOrd.none ∧ q = NeedOrd.none) → SNormO p → SNormO q →
      ∀ lh lt, SNormO (msgCap (NeedOrd.both (msgNone p lh) (msgNone q lt))) ∧
        (msgCap (NeedOrd.both (msgNone p lh) (msgNone q lt)) = NeedOrd.this ∨
          msgCap (NeedOrd.both (msgNone p lh) (msgNone q lt)) = NeedOrd.both (msgNone p lh) (msgNone q lt)) ∧
        msgCap (NeedOrd.both (msgNone p lh) (msgNone q lt)) ≠ NeedOrd.none := by
    intro p q hne hp hq lh lt
    rcases msgCap_cases (NeedOrd.both (msgNone p lh) (msgNone q lt)) with e | e
    · rw [e]; exact ⟨trivial, Or.inl rfl, by simp⟩
    · rw [e]
      refine ⟨?_, Or.inr rfl, by simp⟩
      simp only [SNormO]
      exact ⟨fun e => hne ⟨msgNone_none p lh hp e.1, msgNone_none q lt hq e.2⟩,
        msgNone_norm p lh hp, msgNone_norm q lt hq⟩
  cases d with
  | pair p q =>
    have hd' := hd
    simp only [SNormO] at hd'
    cases c with
    | cell lh lt =>
      simp only [msgOne, ordHed, ordTel, Bool.true_or, decide_true, if_true]
      obtain ⟨k1, k2, k3⟩ := key p q hd'.1 hd'.2.1 hd'.2.2 lh lt
      refine ⟨k1, ?_, k3⟩
      rcases k2 with e | e
      · rw [e]; exact ShDown.this _ _ (snormO_noLaxO _ hd)
      · rw [e]; exact ShDown.bothPair (msgNone_down p lh hd'.2.1) (msgNone_down q lt hd'.2.2)
    | no => simp only [msgOne]; exact ⟨trivial, ShDown.this _ _ (snormO_noLaxO _ hd), by simp⟩
    | yes => simp only [msgOne]; exact ⟨trivial, ShDown.this _ _ (snormO_noLaxO _ hd), by simp⟩
  | both p q =>
    have hd' := hd
    simp only [SNormO] at hd'
    cases c with
    | cell lh lt =>
      simp only [msgOne, ordHed, ordTel, Bool.true_or, decide_true, if_true]
      obtain ⟨k1, k2, k3⟩ := key p q hd'.1 hd'.2.1 hd'.2.2 lh lt
      refine ⟨k1, ?_, k3⟩
      rcases k2 with e | e
      · rw [e]; exact ShDown.this _ _ (snormO_noLaxO _ hd)
      · rw [e]; exact ShDown.both (msgNone_down p lh hd'.2.1) (msgNone_down q lt hd'.2.2)
    | no => simp only [msgOne]; exact ⟨trivial, ShDown.this _ _ (snormO_noLaxO _ hd), by simp⟩
    | yes => simp only [msgOne]; exact ⟨trivial, ShDown.this _ _ (snormO_noLaxO _ hd), by simp⟩
  | none => exact hc.elim
  | this => exact hc.elim
  | lax a b => exact hc.elim

/-- **`+msg-need-ord-kept` on two normal shapes**: the answer is normal, it is the old shape or strictly below
it, and it is `[%none ~]` only when the old shape is. -/
theorem Kept.down {less : Cape} {new old np : NeedOrd} (k : Kept less new old np) :
    SNormO new → SNormO old → SNormO np ∧ ShDown less np old ∧ (np = NeedOrd.none → old = NeedOrd.none) := by
  induction k with
  | same less n => intro hn _; exact ⟨hn, Or.inl rfl, fun e => e⟩
  | this less n => intro _ _; exact ⟨trivial, Or.inl rfl, fun e => e⟩
  | noneR less n =>
    intro hn _
    rw [msgOrd_none_r _ hn]
    exact ⟨msgNone_norm _ _ hn, msgNone_top _ _, fun _ => rfl⟩
  | noneL less o hc =>
    intro _ ho
    rw [msgOrd_none_l _ ho]
    exact ⟨msgNone_norm _ _ ho, msgNone_down _ _ ho, msgNone_none _ _ ho⟩
  | thisL less o hc =>
    intro _ ho
    rw [msgOrd_this_l _ hc]
    obtain ⟨k1, k2, k3⟩ := msgOne_this_down o hc ho less
    exact ⟨k1, k2, fun e => absurd e k3⟩
  | @bb less h t h' t' a b _ _ iha ihb =>
    intro hn ho
    have hn' := hn
    have ho' := ho
    simp only [SNormO] at hn' ho'
    obtain ⟨a1, a2, a3⟩ := iha hn'.2.1 ho'.2.1
    obtain ⟨b1, b2, b3⟩ := ihb hn'.2.2 ho'.2.2
    refine ⟨?_, ShDown.both a2 b2, fun e => by cases e⟩
    simp only [SNormO]
    exact ⟨fun e => ho'.1 ⟨a3 e.1, b3 e.2⟩, a1, b1⟩
  | @bp less h t h' t' a b _ _ iha ihb =>
    intro hn ho
    have hn' := hn
    have ho' := ho
    simp only [SNormO] at hn' ho'
    obtain ⟨a1, a2, a3⟩ := iha hn'.2.1 ho'.2.1
    obtain ⟨b1, b2, b3⟩ := ihb hn'.2.2 ho'.2.2
    refine ⟨?_, ShDown.bothPair a2 b2, fun e => by cases e⟩
    simp only [SNormO]
    exact ⟨fun e => ho'.1 ⟨a3 e.1, b3 e.2⟩, a1, b1⟩
  | @pb less h t h' t' a b _ _ iha ihb =>
    intro hn ho
    have hn' := hn
    have ho' := ho
    simp only [SNormO] at hn' ho'
    obtain ⟨a1, a2, a3⟩ := iha hn'.2.1 ho'.2.1
    obtain ⟨b1, b2, b3⟩ := ihb hn'.2.2 ho'.2.2
    refine ⟨?_, ShDown.both a2 b2, fun e => by cases e⟩
    simp only [SNormO]
    exact ⟨fun e => ho'.1 ⟨a3 e.1, b3 e.2⟩, a1, b1⟩
  | @pp less h t h' t' a b _ _ iha ihb =>
    intro hn ho
    have hn' := hn
    have ho' := ho
    simp only [SNormO] at hn' ho'
    obtain ⟨a1, a2, a3⟩ := iha hn'.2.1 ho'.2.1
    obtain ⟨b1, b2, b3⟩ := ihb hn'.2.2 ho'.2.2
    have hne : ¬ (a = NeedOrd.none ∧ b = NeedOrd.none) := fun e => ho'.1 ⟨a3 e.1, b3 e.2⟩
    rw [consOrd_pair hne]
    refine ⟨?_, ShDown.pair a2 b2, fun e => by cases e⟩
    simp only [SNormO]
    exact ⟨hne, a1, b1⟩

/-- `+msg-need-ord-kept` keeps "strictly normal". -/
theorem msgOrdKept_norm {new old : NeedOrd} {less : Cape} {np : NeedOrd} (hn : SNormO new) (ho : SNormO old)
    (hk : msgOrdKept new old less = some np) : SNormO np :=
  ((msgOrdKept_kept new old less np hk).down hn ho).1

/-- **(i) A shape only loses parts from sweep to sweep**: what `+msg-need-ord-kept` makes of the shape that a
compile finds and the previous shape is the previous shape, or its measure is strictly smaller. -/
theorem msgOrdKept_down {new old : NeedOrd} {less : Cape} {np : NeedOrd} (hn : SNormO new) (ho : SNormO old)
    (hk : msgOrdKept new old less = some np) : np = old ∨ shMu less np < shMu less old :=
  ((msgOrdKept_kept new old less np hk).down hn ho).2.1

/-- `+bake-need-ord` answers with a strictly normal shape, whatever it is given. -/
theorem bakeNeedOrd_norm : ∀ (n : NeedOrd) (k : Sock) (r : NeedOrd), bakeNeedOrd n k = some r → SNormO r
  | NeedOrd.none, k, r, h => by
    simp only [bakeNeedOrd] at h
    cases hb : bakeTest (ordFits NeedOrd.none) k with
    | none => rw [hb] at h; cases h
    | some fit => rw [hb] at h; cases h; trivial
  | NeedOrd.this, k, r, h => by
    simp only [bakeNeedOrd] at h
    cases hb : bakeTest (ordFits NeedOrd.this) k with
    | none => rw [hb] at h; cases h
    | some fit => rw [hb] at h; cases h; split <;> trivial
  | NeedOrd.lax a b, k, r, h => by
    simp only [bakeNeedOrd] at h
    cases hb : bakeTest (ordFits (NeedOrd.lax a b)) k with
    | none => rw [hb] at h; cases h
    | some fit => rw [hb] at h; cases fit <;> cases h; trivial
  | NeedOrd.pair p q, k, r, h => by
    simp only [bakeNeedOrd] at h
    cases hb : bakeTest (ordFits (NeedOrd.pair p q)) k with
    | none => rw [hb] at h; cases h
    | some fit =>
      rw [hb] at h
      cases fit with
      | true => cases h; trivial
      | false =>
        obtain ⟨l, r', hl, hr, rfl⟩ := bind_map_some h
        have nl := bakeNeedOrd_norm p _ l hl
        have nr := bakeNeedOrd_norm q _ r' hr
        by_cases hne : l = NeedOrd.none ∧ r' = NeedOrd.none
        · unfold consOrd; rw [if_pos hne]; trivial
        · rw [consOrd_pair hne]; simp only [SNormO]; exact ⟨hne, nl, nr⟩
  | NeedOrd.both p q, k, r, h => by
    simp only [bakeNeedOrd] at h
    cases hb : bakeTest (ordFits (NeedOrd.both p q)) k with
    | none => rw [hb] at h; cases h
    | some fit =>
      rw [hb] at h
      cases fit with
      | true => cases h; trivial
      | false =>
        obtain ⟨l, r', hl, hr, rfl⟩ := bind_map_some h
        have nl := bakeNeedOrd_norm p _ l hl
        have nr := bakeNeedOrd_norm q _ r' hr
        by_cases hne : l = NeedOrd.none ∧ r' = NeedOrd.none
        · unfold consOrd; rw [if_pos hne]; trivial
        · rw [consOrd_pair hne]; simp only [SNormO]; exact ⟨hne, nl, nr⟩

/-! ## (ii) What is read first thing only shrinks -/

/-- **The measure of what a member reads first thing.** -/
def suNu : NeedOrd → Nat
  | NeedOrd.none => 0
  | NeedOrd.this => 1
  | NeedOrd.pair p q => suNu p + suNu q + 2
  | NeedOrd.both h t => suNu h + suNu t + 3
  | NeedOrd.lax h t => suNu h + suNu t + 3

/-- `x` is `y`, or its measure is strictly smaller. -/
def SuDown (x y : NeedOrd) : Prop := x = y ∨ suNu x < suNu y

theorem SuDown.le {x y : NeedOrd} (h : SuDown x y) : suNu x ≤ suNu y := by
  rcases h with h | h
  · rw [h]; exact Nat.le_refl _
  · exact Nat.le_of_lt h

/-- The end of `+meet-sure` on two halves that went down: a cell of them (the same cell, or a smaller one), or
`%this`; its measure is below that of a cell of the old halves, and equal only at that cell. -/
theorem meetEnd_false {x y p q : NeedOrd} (hx : SuDown x p) (hy : SuDown y q) :
    meetEnd false x y = NeedOrd.pair p q ∨ suNu (meetEnd false x y) < suNu p + suNu q + 2 := by
  unfold meetEnd
  by_cases hne : x = NeedOrd.none ∧ y = NeedOrd.none
  · right
    have e : consOrd x y = NeedOrd.none := by unfold consOrd; rw [if_pos hne]
    rw [e]; simp only [suNu]; omega
  · rw [consOrd_pair hne]
    simp only [Bool.false_eq_true, if_false]
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · left; rw [hx, hy]
      · right; simp only [suNu]; rw [hx]; omega
    · right
      have := hy.le
      simp only [suNu]; omega

theorem meetEnd_true {x y p q : NeedOrd} (hx : SuDown x p) (hy : SuDown y q) :
    meetEnd true x y = NeedOrd.both p q ∨ suNu (meetEnd true x y) < suNu p + suNu q + 3 := by
  unfold meetEnd
  by_cases hne : x = NeedOrd.none ∧ y = NeedOrd.none
  · right
    have e : consOrd x y = NeedOrd.none := by unfold consOrd; rw [if_pos hne]
    rw [e]; simp only [suNu]; omega
  · rw [consOrd_pair hne]
    simp only [if_true]
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · left; rw [hx, hy]
      · right; simp only [suNu]; rw [hx]; omega
    · right
      have := hy.le
      simp only [suNu]; omega

/-- A cell of two halves that went down is strictly below a `%both` or a `%lax` of the old halves. -/
theorem meetEnd_false_lt {x y p q : NeedOrd} (hx : SuDown x p) (hy : SuDown y q) :
    suNu (meetEnd false x y) < suNu p + suNu q + 3 := by
  rcases meetEnd_false hx hy with e | e
  · rw [e]; simp only [suNu]; omega
  · omega

/-- **(ii) `+meet-sure` goes down**: `meetSure a b` is `b`, or its measure is strictly smaller than that of `b`. -/
theorem meetSure_down : ∀ a b : NeedOrd, SuDown (meetSure a b) b := by
  intro a
  induction a with
  | none =>
    intro b
    cases b with
    | none => exact Or.inl rfl
    | this => exact Or.inr (by simp [meetSure, suNu])
    | pair p q => exact Or.inr (by simp [meetSure, suNu])
    | both p q => exact Or.inr (by simp [meetSure, suNu])
    | lax p q => exact Or.inr (by simp [meetSure, suNu])
  | this =>
    intro b
    cases b with
    | none => exact Or.inl (by simp [meetSure])
    | this => exact Or.inl (by simp [meetSure])
    | pair p q => exact Or.inr (by simp [meetSure, suNu])
    | both p q => exact Or.inr (by simp [meetSure, suNu])
    | lax p q => exact Or.inr (by simp [meetSure, suNu])
  | pair p q ihp ihq =>
    intro b
    by_cases e : NeedOrd.pair p q = b
    · left; simp only [meetSure, if_pos e]
    · cases b with
      | none => left; simp [meetSure]
      | this => left; simp [meetSure]
      | pair p' q' =>
        simp only [meetSure, if_neg e]
        rcases meetEnd_false (ihp p') (ihq q') with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [suNu]; exact h)
      | both p' q' =>
        simp only [meetSure, if_neg e]
        exact Or.inr (by simp only [suNu]; exact meetEnd_false_lt (ihp p') (ihq q'))
      | lax p' q' =>
        simp only [meetSure, if_neg e]
        exact Or.inr (by simp only [suNu]; exact meetEnd_false_lt (ihp p') (ihq q'))
  | both p q ihp ihq =>
    intro b
    by_cases e : NeedOrd.both p q = b
    · left; simp only [meetSure, if_pos e]
    · cases b with
      | none => left; simp [meetSure]
      | this => left; simp [meetSure]
      | pair p' q' =>
        simp only [meetSure, if_neg e]
        rcases meetEnd_false (ihp p') (ihq q') with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [suNu]; exact h)
      | both p' q' =>
        simp only [meetSure, if_neg e]
        rcases meetEnd_true (ihp p') (ihq q') with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [suNu]; exact h)
      | lax p' q' =>
        simp only [meetSure, if_neg e]
        exact Or.inr (by simp only [suNu]; exact meetEnd_false_lt (ihp p') (ihq q'))
  | lax p q ihp ihq =>
    intro b
    by_cases e : NeedOrd.lax p q = b
    · left; simp only [meetSure, if_pos e]
    · cases b with
      | none => left; simp [meetSure]
      | this => left; simp [meetSure]
      | pair p' q' =>
        simp only [meetSure, if_neg e]
        rcases meetEnd_false (ihp p') (ihq q') with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [suNu]; exact h)
      | both p' q' =>
        simp only [meetSure, if_neg e]
        exact Or.inr (by simp only [suNu]; exact meetEnd_false_lt (ihp p') (ihq q'))
      | lax p' q' =>
        simp only [meetSure, if_neg e]
        exact Or.inr (by simp only [suNu]; exact meetEnd_false_lt (ihp p') (ihq q'))

end Formalization.SkaModel.Total
