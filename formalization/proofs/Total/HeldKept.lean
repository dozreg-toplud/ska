import proofs.Total.MsgKept
import proofs.Total.HeldOut

/-! # `+held-out` behind `+msg-need-ord-kept`: the shape of a member still only goes down

`member` of `+compile-scc-in` in a sweep stores, for a function that has a shape already,
`(held-out (msg-need-ord-kept need-new old lor) fre)`.  Master's sweep loop ends because `+msg-need-ord-kept` gives
the old shape or one strictly below it in the measure `shMu` (`msgOrdKept_down`, `MsgKept.lean`).  `+held-out` by
itself is a step UP in that measure: under a cell of `fre` it turns a `%both` (1 more than its halves) into a cell
(2 more).  The loop ends all the same, with the same measure, because of what the stored shapes are:

**`heldKept_down`**: when the old shape is strictly normal and has no `%both` where `fre` is a cell (`HeldFree`,
`HeldOut.lean`), the stored shape is strictly normal, `HeldFree` again, and it is the old shape or strictly below
it under the cape of the lore.  `hel` and `fre` are arbitrary capes.

Every stored shape is `HeldFree`: the first is `+bake-need-ord` of what `+held-out` returned (`heldOut_free`,
`bakeNeedOrd_free`), a later one is what `+held-out` returned.

Why the step up is paid for.  Under a cell of `fre` the old shape is `%none`, `%this` or a cell.  A `%both` comes
out of the kept meet there only against a cell of the old shape, and its halves are the kept meets of the halves,
or `msgNone` of them: each is its old half or below it.  `+held-out` makes the cell of the `+full-ord` of the
halves, and `+full-ord` only lowers the measure (`fullOrd_down`: `%none` becomes `%this`, a cell becomes a `%both`).
So the new cell is below the old cell part by part.  Against `%none` of the old shape, the new shape is what
`msgNone` makes, and its `+held-out` is still below `%none` under the cape of the lore (`msgNone_topH`).

Refutation attempt for an old shape that is not `HeldFree`: old and new both `[%both [%this ~] [%this ~]]` under a
cell of `fre`.  The kept meet is that shape, `+held-out` returns the cell of two `%this`, with the measure 2
against 1.  So the statement fails without `HeldFree`, and it is a hypothesis here, kept by the loop.

Also here: `fullOrd_snormE`, `heldOut_snormE`: the two arms return on a strictly normal shape, with a strictly
normal shape, for every `fre`. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

theorem cape_cases (f : Cape) : capeAtom f = true ∨ ∃ fh ft, f = Cape.cell fh ft := by
  cases f <;> simp [capeAtom]

theorem ShDown.trans {c : Cape} {x y z : NeedOrd} (h1 : ShDown c x y) (h2 : ShDown c y z) : ShDown c x z := by
  rcases h1 with h1 | h1
  · rw [h1]; exact h2
  · rcases h2 with h2 | h2
    · rw [← h2]; exact Or.inr h1
    · exact Or.inr (Nat.lt_trans h1 h2)

theorem heldOut_none_eq (f : Cape) : heldOut NeedOrd.none f = some NeedOrd.none := by cases f <;> rfl

theorem heldOut_this_eq (f : Cape) : heldOut NeedOrd.this f = some NeedOrd.this := by cases f <;> rfl

/-! ## The two arms keep "strictly normal" -/

/-- **`+full-ord` returns** on a strictly normal shape, with a strictly normal shape. -/
theorem fullOrd_snormE : ∀ (a : NeedOrd) (f : Cape), SNormO a → ∃ r, fullOrd a f = some r ∧ SNormO r := by
  intro a
  induction a with
  | none => intro f _; exact ⟨NeedOrd.this, by simp [fullOrd], trivial⟩
  | this => intro f _; exact ⟨NeedOrd.this, by simp [fullOrd], trivial⟩
  | lax a b _ _ => intro f h; simp only [SNormO] at h
  | both p q _ _ => intro f h; exact ⟨NeedOrd.both p q, by simp [fullOrd], h⟩
  | pair p q ihp ihq =>
    intro f h
    simp only [SNormO] at h
    cases f with
    | cell fh ft =>
      obtain ⟨a, ha, na⟩ := ihp fh h.2.1
      obtain ⟨b, hb, nb⟩ := ihq ft h.2.2
      exact ⟨NeedOrd.pair a b, by simp [fullOrd, ha, hb], by simp only [SNormO]; exact ⟨fun e => fullOrd_ne_none ha e.1, na, nb⟩⟩
    | yes => exact ⟨NeedOrd.both p q, by simp [fullOrd], by simp only [SNormO]; exact h⟩
    | no => exact ⟨NeedOrd.both p q, by simp [fullOrd], by simp only [SNormO]; exact h⟩

/-- **`+held-out` returns** on a strictly normal shape, with a strictly normal shape, for every `fre`. -/
theorem heldOut_snormE : ∀ (n : NeedOrd) (f : Cape), SNormO n → ∃ m, heldOut n f = some m ∧ SNormO m := by
  intro n
  induction n with
  | none => intro f h; exact ⟨NeedOrd.none, by cases f <;> rfl, h⟩
  | this => intro f h; exact ⟨NeedOrd.this, by cases f <;> rfl, h⟩
  | lax a b _ _ => intro f h; simp only [SNormO] at h
  | pair p q ihp ihq =>
    intro f h
    simp only [SNormO] at h
    cases f with
    | cell fh ft =>
      obtain ⟨a, ha, na⟩ := ihp fh h.2.1
      obtain ⟨b, hb, nb⟩ := ihq ft h.2.2
      refine ⟨NeedOrd.pair a b, by simp [heldOut, ha, hb], ?_⟩
      simp only [SNormO]
      exact ⟨fun e => h.1 ⟨heldOut_none (e.1 ▸ ha), heldOut_none (e.2 ▸ hb)⟩, na, nb⟩
    | yes => exact ⟨_, heldOut_atom _ rfl, by simp only [SNormO]; exact h⟩
    | no => exact ⟨_, heldOut_atom _ rfl, by simp only [SNormO]; exact h⟩
  | both p q ihp ihq =>
    intro f h
    simp only [SNormO] at h
    cases f with
    | cell fh ft =>
      obtain ⟨a, ha, na⟩ := ihp fh h.2.1
      obtain ⟨b, hb, nb⟩ := ihq ft h.2.2
      obtain ⟨a', ha', na'⟩ := fullOrd_snormE a fh na
      obtain ⟨b', hb', nb'⟩ := fullOrd_snormE b ft nb
      exact ⟨NeedOrd.pair a' b', by simp [heldOut, ha, hb, ha', hb'],
        by simp only [SNormO]; exact ⟨fun e => fullOrd_ne_none ha' e.1, na', nb'⟩⟩
    | yes => exact ⟨_, heldOut_atom _ rfl, by simp only [SNormO]; exact h⟩
    | no => exact ⟨_, heldOut_atom _ rfl, by simp only [SNormO]; exact h⟩

/-- `+full-ord` of a strictly normal shape is strictly normal. -/
theorem fullOrd_snorm (a : NeedOrd) (f : Cape) (r : NeedOrd) (hn : SNormO a) (h : fullOrd a f = some r) :
    SNormO r := by
  obtain ⟨r', e, sr⟩ := fullOrd_snormE a f hn
  rw [e] at h; cases h
  exact sr

/-- **`+held-out` of a strictly normal shape is strictly normal.** -/
theorem heldOut_snorm (n : NeedOrd) (f : Cape) (m : NeedOrd) (hn : SNormO n) (h : heldOut n f = some m) :
    SNormO m := by
  obtain ⟨m', e, sm⟩ := heldOut_snormE n f hn
  rw [e] at h; cases h
  exact sm

/-! ## The measure -/

/-- **`+full-ord` only lowers the measure**: `%none` becomes `%this`, a cell becomes a `%both` or the cell of the
`+full-ord` of its halves. -/
theorem fullOrd_down : ∀ (a : NeedOrd) (f c : Cape) (r : NeedOrd), fullOrd a f = some r → ShDown c r a := by
  intro a
  induction a with
  | none =>
    intro f c r h
    simp only [fullOrd, Option.some.injEq] at h; subst h
    exact Or.inr (by rw [shMu_this, shMu_none]; exact capeNone_pos c)
  | this => intro f c r h; simp only [fullOrd, Option.some.injEq] at h; subst h; exact Or.inl rfl
  | lax a b _ _ => intro f c r h; simp [fullOrd] at h
  | both p q _ _ => intro f c r h; simp only [fullOrd, Option.some.injEq] at h; subst h; exact Or.inl rfl
  | pair p q ihp ihq =>
    intro f c r h
    cases f with
    | cell fh ft =>
      simp only [fullOrd, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      exact ShDown.pair (ihp _ _ _ ha) (ihq _ _ _ hb)
    | yes =>
      simp only [fullOrd, Option.some.injEq] at h; subst h
      exact Or.inr (by rw [shMu_both, shMu_pair]; omega)
    | no =>
      simp only [fullOrd, Option.some.injEq] at h; subst h
      exact Or.inr (by rw [shMu_both, shMu_pair]; omega)

/-- **`+held-out` of what `msgNone` makes is below `[%none ~]`**, under the cape of the lore. -/
theorem msgNone_topH : ∀ (d : NeedOrd) (l : Lore) (f : Cape) (np : NeedOrd),
    heldOut (msgNone d l) f = some np → ShDown (loreCape l) np NeedOrd.none := by
  intro d
  induction d with
  | none =>
    intro l f np h
    rw [show msgNone NeedOrd.none l = NeedOrd.none from rfl, heldOut_none_eq] at h
    cases h; exact Or.inl rfl
  | this =>
    intro l f np h
    rw [show msgNone NeedOrd.this l = NeedOrd.this from rfl, heldOut_this_eq] at h
    cases h; exact Or.inr (by rw [shMu_this, shMu_none]; exact capeNone_pos _)
  | lax a b _ _ =>
    intro l f np h
    rcases cape_cases f with ha | ⟨fh, ft, rfl⟩
    · rw [heldOut_atom _ ha] at h; cases h; exact msgNone_top _ l
    · rw [show msgNone (NeedOrd.lax a b) l = NeedOrd.lax a b from rfl] at h
      simp [heldOut] at h
  | pair p q ihp ihq =>
    intro l f np h
    rcases cape_cases f with ha | ⟨fh, ft, rfl⟩
    · rw [heldOut_atom _ ha] at h; cases h; exact msgNone_top _ l
    · have hthis : ∀ np, heldOut NeedOrd.this (Cape.cell fh ft) = some np → ShDown (loreCape l) np NeedOrd.none := by
        intro np h
        rw [heldOut_this_eq] at h; cases h
        exact Or.inr (by rw [shMu_this, shMu_none]; exact capeNone_pos _)
      cases hf : l.flat with
      | true => rw [msgNone_pair_flat p q hf] at h; exact hthis _ h
      | false =>
        rw [msgNone_pair_split p q hf] at h
        rcases msgCapL_cases l (consOrd (msgNone p l.hed) (msgNone q l.tel)) with e | e
        · rw [e] at h; exact hthis _ h
        · rw [e] at h
          by_cases hne : msgNone p l.hed = NeedOrd.none ∧ msgNone q l.tel = NeedOrd.none
          · have e2 : consOrd (msgNone p l.hed) (msgNone q l.tel) = NeedOrd.none := by
              unfold consOrd; rw [ite_eq_left hne]
            rw [e2, heldOut_none_eq] at h
            cases h; exact Or.inl rfl
          · rw [consOrd_pair hne] at h
            simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
            obtain ⟨a, ha, b, hb, rfl⟩ := h
            have h1 := (ihp l.hed fh a ha).le
            have h2 := (ihq l.tel ft b hb).le
            rw [shMu_none] at h1 h2
            refine Or.inr ?_
            rw [loreCape_split hf, shMu_pair, shMu_none]
            simp only [capeHed, capeTel, capeNone]
            omega
  | both p q ihp ihq =>
    intro l f np h
    rcases cape_cases f with ha | ⟨fh, ft, rfl⟩
    · rw [heldOut_atom _ ha] at h; cases h; exact msgNone_top _ l
    · have hthis : ∀ np, heldOut NeedOrd.this (Cape.cell fh ft) = some np → ShDown (loreCape l) np NeedOrd.none := by
        intro np h
        rw [heldOut_this_eq] at h; cases h
        exact Or.inr (by rw [shMu_this, shMu_none]; exact capeNone_pos _)
      cases hf : l.flat with
      | true => rw [msgNone_both_flat p q hf] at h; exact hthis _ h
      | false =>
        rw [msgNone_both_split p q hf] at h
        rcases msgCapL_cases l (NeedOrd.both (msgNone p l.hed) (msgNone q l.tel)) with e | e
        · rw [e] at h; exact hthis _ h
        · rw [e] at h
          simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨a, ha, a', ha', b, hb, b', hb', rfl⟩ := h
          have h1 := (ihp l.hed fh a ha).le
          have h2 := (ihq l.tel ft b hb).le
          have h3 := (fullOrd_down a fh (loreCape l.hed) a' ha').le
          have h4 := (fullOrd_down b ft (loreCape l.tel) b' hb').le
          rw [shMu_none] at h1 h2
          refine Or.inr ?_
          rw [loreCape_split hf, shMu_pair, shMu_none]
          simp only [capeHed, capeTel, capeNone]
          omega

/-- **`+held-out` of `msgNone` of a normal `HeldFree` shape is below the shape**, and is `[%none ~]` only when
the shape is. -/
theorem msgNone_downH : ∀ (d : NeedOrd) (l : Lore) (f : Cape) (np : NeedOrd), SNormO d → HeldFree d f →
    heldOut (msgNone d l) f = some np → ShDown (loreCape l) np d ∧ (np = NeedOrd.none → d = NeedOrd.none) := by
  intro d
  induction d with
  | none =>
    intro l f np _ _ h
    rw [show msgNone NeedOrd.none l = NeedOrd.none from rfl, heldOut_none_eq] at h
    cases h; exact ⟨Or.inl rfl, fun _ => rfl⟩
  | this =>
    intro l f np _ _ h
    rw [show msgNone NeedOrd.this l = NeedOrd.this from rfl, heldOut_this_eq] at h
    cases h; exact ⟨Or.inl rfl, fun e => e⟩
  | lax a b _ _ => intro l f np hd _ _; simp only [SNormO] at hd
  | pair p q ihp ihq =>
    intro l f np hd hfr h
    rcases cape_cases f with ha | ⟨fh, ft, rfl⟩
    · rw [heldOut_atom _ ha] at h; cases h
      exact ⟨msgNone_down _ l hd, msgNone_none _ l hd⟩
    · have hd' := hd
      simp only [SNormO] at hd'
      simp only [HeldFree] at hfr
      have hthis : ∀ np, heldOut NeedOrd.this (Cape.cell fh ft) = some np →
          ShDown (loreCape l) np (NeedOrd.pair p q) ∧ (np = NeedOrd.none → NeedOrd.pair p q = NeedOrd.none) := by
        intro np h
        rw [heldOut_this_eq] at h; cases h
        exact ⟨ShDown.this _ _ (snormO_noLaxO _ hd), fun e => by cases e⟩
      cases hf : l.flat with
      | true => rw [msgNone_pair_flat p q hf] at h; exact hthis _ h
      | false =>
        rw [msgNone_pair_split p q hf] at h
        rcases msgCapL_cases l (consOrd (msgNone p l.hed) (msgNone q l.tel)) with e | e
        · rw [e] at h; exact hthis _ h
        · rw [e] at h
          have hne : ¬ (msgNone p l.hed = NeedOrd.none ∧ msgNone q l.tel = NeedOrd.none) := fun e =>
            hd'.1 ⟨msgNone_none p l.hed hd'.2.1 e.1, msgNone_none q l.tel hd'.2.2 e.2⟩
          rw [consOrd_pair hne] at h
          simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨a, ha, b, hb, rfl⟩ := h
          have da := (ihp l.hed fh a hd'.2.1 hfr.1 ha).1
          have db := (ihq l.tel ft b hd'.2.2 hfr.2 hb).1
          rw [loreCape_hed] at da
          rw [loreCape_tel] at db
          exact ⟨ShDown.pair da db, fun e => by cases e⟩
  | both p q _ _ =>
    intro l f np hd hfr h
    rcases cape_cases f with ha | ⟨fh, ft, rfl⟩
    · rw [heldOut_atom _ ha] at h; cases h
      exact ⟨msgNone_down _ l hd, msgNone_none _ l hd⟩
    · simp [HeldFree] at hfr

/-- Where `fre` is no cell, `+held-out` changes nothing and the law is master's. -/
theorem Kept.downH_atom {less : Lore} {new old x : NeedOrd} (k : Kept less new old x) {fre : Cape} {np : NeedOrd}
    (ha : capeAtom fre = true) (hn : SNormO new) (ho : SNormO old) (h : heldOut x fre = some np) :
    SNormO np ∧ ShDown (loreCape less) np old ∧ (np = NeedOrd.none → old = NeedOrd.none) := by
  rw [heldOut_atom _ ha] at h
  cases h
  exact k.down hn ho

/-- **`+held-out` behind `+msg-need-ord-kept` on two normal shapes, the old one `HeldFree`**: the answer is
normal, it is the old shape or strictly below it, and it is `[%none ~]` only when the old shape is.  For every
lore and every `fre`. -/
theorem Kept.downH {less : Lore} {new old x : NeedOrd} (k : Kept less new old x) :
    ∀ (fre : Cape) (np : NeedOrd), SNormO new → SNormO old → HeldFree old fre → heldOut x fre = some np →
      SNormO np ∧ ShDown (loreCape less) np old ∧ (np = NeedOrd.none → old = NeedOrd.none) := by
  induction k with
  | same less n =>
    intro fre np hn _ hf h
    rw [heldOut_of_free n fre hf] at h
    cases h
    exact ⟨hn, Or.inl rfl, fun e => e⟩
  | this less n =>
    intro fre np _ _ _ h
    rw [heldOut_this_eq] at h
    cases h
    exact ⟨trivial, Or.inl rfl, fun e => e⟩
  | noneR less n =>
    intro fre np hn _ _ h
    rw [msgOrd_none_r _ hn] at h
    exact ⟨heldOut_snorm _ _ _ (msgNone_norm _ _ hn) h, msgNone_topH _ _ _ _ h, fun _ => rfl⟩
  | noneL less o hc =>
    intro fre np _ ho hf h
    rw [msgOrd_none_l _ ho] at h
    obtain ⟨d1, d2⟩ := msgNone_downH o less fre np ho hf h
    exact ⟨heldOut_snorm _ _ _ (msgNone_norm _ _ ho) h, d1, d2⟩
  | thisL less o hc =>
    intro fre np hn ho hf h
    rcases cape_cases fre with ha | ⟨fh, ft, rfl⟩
    · exact (Kept.thisL less o hc).downH_atom ha hn ho h
    · rw [msgOrd_this_l _ hc] at h
      have hthis : ∀ np, heldOut NeedOrd.this (Cape.cell fh ft) = some np →
          SNormO np ∧ ShDown (loreCape less) np o ∧ (np = NeedOrd.none → o = NeedOrd.none) := by
        intro np h
        rw [heldOut_this_eq] at h; cases h
        exact ⟨trivial, ShDown.this _ _ (snormO_noLaxO _ ho), fun e => by cases e⟩
      cases o with
      | pair p q =>
        have ho' := ho
        simp only [SNormO] at ho'
        simp only [HeldFree] at hf
        rcases msgOne_this_cases (NeedOrd.pair p q) less with e | e
        · rw [e] at h; exact hthis _ h
        · rw [e] at h
          simp only [ordHed, ordTel] at h
          rcases msgCapL_cases less (NeedOrd.both (msgNone p less.hed) (msgNone q less.tel)) with e2 | e2
          · rw [e2] at h; exact hthis _ h
          · rw [e2] at h
            simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
            obtain ⟨a, ha, a', ha', b, hb, b', hb', rfl⟩ := h
            have da := (msgNone_downH p less.hed fh a ho'.2.1 hf.1 ha).1
            have db := (msgNone_downH q less.tel ft b ho'.2.2 hf.2 hb).1
            rw [loreCape_hed] at da
            rw [loreCape_tel] at db
            have sa := heldOut_snorm _ _ _ (msgNone_norm p less.hed ho'.2.1) ha
            have sb := heldOut_snorm _ _ _ (msgNone_norm q less.tel ho'.2.2) hb
            refine ⟨?_, ShDown.pair ((fullOrd_down a fh _ a' ha').trans da) ((fullOrd_down b ft _ b' hb').trans db),
              fun e => by cases e⟩
            simp only [SNormO]
            exact ⟨fun e => fullOrd_ne_none ha' e.1, fullOrd_snorm _ _ _ sa ha', fullOrd_snorm _ _ _ sb hb'⟩
      | both p q => simp [HeldFree] at hf
      | none => exact hc.elim
      | this => exact hc.elim
      | lax a b => exact hc.elim
  | @bb less h t h' t' a b ka kb _ _ =>
    intro fre np hn ho hf hh
    rcases cape_cases fre with ha | ⟨fh, ft, rfl⟩
    · exact (Kept.bb ka kb).downH_atom ha hn ho hh
    · simp [HeldFree] at hf
  | @pb less h t h' t' a b ka kb _ _ =>
    intro fre np hn ho hf hh
    rcases cape_cases fre with ha | ⟨fh, ft, rfl⟩
    · exact (Kept.pb ka kb).downH_atom ha hn ho hh
    · simp [HeldFree] at hf
  | @bp less h t h' t' a b ka kb iha ihb =>
    intro fre np hn ho hf hh
    rcases cape_cases fre with ha | ⟨fh, ft, rfl⟩
    · exact (Kept.bp ka kb).downH_atom ha hn ho hh
    · have hn' := hn
      have ho' := ho
      simp only [SNormO] at hn' ho'
      simp only [HeldFree] at hf
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hh
      obtain ⟨a1, ha1, a2, ha2, b1, hb1, b2, hb2, rfl⟩ := hh
      obtain ⟨sa, da, _⟩ := iha fh a1 hn'.2.1 ho'.2.1 hf.1 ha1
      obtain ⟨sb, db, _⟩ := ihb ft b1 hn'.2.2 ho'.2.2 hf.2 hb1
      rw [loreCape_hed] at da
      rw [loreCape_tel] at db
      refine ⟨?_, ShDown.pair ((fullOrd_down a1 fh _ a2 ha2).trans da) ((fullOrd_down b1 ft _ b2 hb2).trans db),
        fun e => by cases e⟩
      simp only [SNormO]
      exact ⟨fun e => fullOrd_ne_none ha2 e.1, fullOrd_snorm _ _ _ sa ha2, fullOrd_snorm _ _ _ sb hb2⟩
  | @pp less h t h' t' a b ka kb iha ihb =>
    intro fre np hn ho hf hh
    rcases cape_cases fre with ha | ⟨fh, ft, rfl⟩
    · exact (Kept.pp ka kb).downH_atom ha hn ho hh
    · have hn' := hn
      have ho' := ho
      simp only [SNormO] at hn' ho'
      simp only [HeldFree] at hf
      obtain ⟨_, _, a3⟩ := ka.down hn'.2.1 ho'.2.1
      obtain ⟨_, _, b3⟩ := kb.down hn'.2.2 ho'.2.2
      have hne : ¬ (a = NeedOrd.none ∧ b = NeedOrd.none) := fun e => ho'.1 ⟨a3 e.1, b3 e.2⟩
      rw [consOrd_pair hne] at hh
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hh
      obtain ⟨a1, ha1, b1, hb1, rfl⟩ := hh
      obtain ⟨sa, da, na⟩ := iha fh a1 hn'.2.1 ho'.2.1 hf.1 ha1
      obtain ⟨sb, db, nb⟩ := ihb ft b1 hn'.2.2 ho'.2.2 hf.2 hb1
      rw [loreCape_hed] at da
      rw [loreCape_tel] at db
      refine ⟨?_, ShDown.pair da db, fun e => by cases e⟩
      simp only [SNormO]
      exact ⟨fun e => ho'.1 ⟨na e.1, nb e.2⟩, sa, sb⟩

/-- **The shape that a sweep stores for a member only goes down**: `(held-out (msg-need-ord-kept new old lor) fre)`
of two strictly normal shapes, the old one `HeldFree` under `fre`, is strictly normal, `HeldFree` under `fre`,
and it is the old shape or strictly below it in the measure under the cape of the lore.  For every `hel` (in the
lore) and every `fre`. -/
theorem heldKept_down {new old k np : NeedOrd} {less : Lore} {fre : Cape} (hn : SNormO new) (ho : SNormO old)
    (hf : HeldFree old fre) (hk : msgOrdKept new old less = some k) (hh : heldOut k fre = some np) :
    SNormO np ∧ HeldFree np fre ∧ (np = old ∨ shMu (loreCape less) np < shMu (loreCape less) old) := by
  obtain ⟨s, d, _⟩ := (msgOrdKept_kept new old less k hk).downH fre np hn ho hf hh
  exact ⟨s, heldOut_free _ _ _ hh, d⟩

end Formalization.SkaModel.Total
