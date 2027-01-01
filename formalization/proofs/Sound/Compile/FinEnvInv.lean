import proofs.Sound.Compile.FinEnvSure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The fields `nolax`, `surNoLax` and `bell` of the driver's environment

Item C, second part.  The three fields of `EnvOK` that are facts about the driver's STATE (not about one
definition): the need of a callee holds no `%lax`, its sure need holds none, and its bell has a sock.  They are
an invariant of the steps of `Drv.compileAll`, proved here with no premise besides `HotOK` (the same three facts
of the hot jets, an input of the compile):

* what one compile gives: `memberSweep_nl` (a sweep: `+bake-need-ord` makes no `%lax`, `+msg-need-ord-kept` keeps
  none, `+sure-of` makes none, `+meet-sure` keeps none), `memberDone_nl` (the final pass, on
  `Total.memberDone_noLax`); both return only at a bell with a sock (`?>  ?=(^ less.b)`, Hoon 4153);
* the folds: `mayOne`, `sweepOne`, `sweepLoop`, `finalOne`, `final`, `compileScc`, `compileAll`,
  `compileUnary`;
* the result (`compileAll_ok`, `compileUnary_ok`): the caches that a run of the driver returns and EVERY compile that it
  logged keep the invariant (`CacheOK`, `LogOK`).  `envOK_envOf` (`FinEnvSure.lean`) takes the same facts as its
  premises `hnd` and `hsl`.

The bell of a member of the SCC that has not been compiled yet has the need `[%none ~]` (`+callee-need`, Hoon
4670): that its sock is not `%void` is read off the final pass, which compiles every member and returned. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap ordHalves consOrd)

/-! ## Shapes with no `%lax` -/

theorem sureNoLax_eq : ∀ n : NeedOrd, sureNoLax n = ordNoLax n
  | NeedOrd.none => rfl
  | NeedOrd.this => rfl
  | NeedOrd.lax _ _ => rfl
  | NeedOrd.pair p q => by simp only [sureNoLax, ordNoLax, sureNoLax_eq p, sureNoLax_eq q]
  | NeedOrd.both p q => by simp only [sureNoLax, ordNoLax, sureNoLax_eq p, sureNoLax_eq q]

theorem nl_of_total : ∀ n : NeedOrd, Total.NoLaxO n → ordNoLax n = true
  | NeedOrd.none, _ => rfl
  | NeedOrd.this, _ => rfl
  | NeedOrd.lax _ _, h => by simp [Total.NoLaxO] at h
  | NeedOrd.pair p q, h => by
    simp only [ordNoLax, Bool.and_eq_true]; exact ⟨nl_of_total p h.1, nl_of_total q h.2⟩
  | NeedOrd.both p q, h => by
    simp only [ordNoLax, Bool.and_eq_true]; exact ⟨nl_of_total p h.1, nl_of_total q h.2⟩

theorem nl_pair {p q : NeedOrd} (hp : ordNoLax p = true) (hq : ordNoLax q = true) :
    ordNoLax (NeedOrd.pair p q) = true := by simp [ordNoLax, hp, hq]

theorem nl_both {p q : NeedOrd} (hp : ordNoLax p = true) (hq : ordNoLax q = true) :
    ordNoLax (NeedOrd.both p q) = true := by simp [ordNoLax, hp, hq]

theorem nl_consOrd {a b : NeedOrd} (ha : ordNoLax a = true) (hb : ordNoLax b = true) :
    ordNoLax (consOrd a b) = true := by
  unfold consOrd
  split
  · rfl
  · exact nl_pair ha hb

theorem nl_uniBoth {a b : NeedOrd} (ha : ordNoLax a = true) (hb : ordNoLax b = true) :
    ordNoLax (uniBoth a b) = true := by
  have h := nl_consOrd ha hb
  unfold uniBoth
  cases hc : consOrd a b with
  | pair p q => rw [hc] at h; exact h
  | none => rfl
  | this => rfl
  | both _ _ => rfl
  | lax _ _ => rfl

/-- **`+uni-need-ord` of two shapes without `%lax` has none.** -/
theorem nl_uniOrd : ∀ (a b : NeedOrd), ordNoLax a = true → ordNoLax b = true → ordNoLax (uniOrd a b) = true := by
  intro a
  induction a with
  | none => intro b _ hb; rw [Total.uni_none_l]; exact hb
  | this =>
    intro b _ hb
    cases b with
    | none => rw [Total.uni_none_r]; rfl
    | this => rw [uniOrd]; simp [ordNoLax]
    | pair p q => rw [uniOrd]; simpa [ordNoLax] using hb
    | both h t => rw [uniOrd]; simpa [ordNoLax] using hb
    | lax h t => simp [ordNoLax] at hb
  | lax _ _ _ _ => intro b ha _; simp [ordNoLax] at ha
  | pair p q ihp ihq =>
    intro b ha hb
    have ha' := ha
    simp only [ordNoLax, Bool.and_eq_true] at ha'
    cases b with
    | none => rw [Total.uni_none_r]; exact ha
    | this => rw [uniOrd]; simpa [ordNoLax] using ha'
    | lax h t => simp [ordNoLax] at hb
    | pair p' q' =>
      simp only [ordNoLax, Bool.and_eq_true] at hb
      rw [uniOrd]
      split
      · exact ha
      · exact nl_consOrd (ihp _ ha'.1 hb.1) (ihq _ ha'.2 hb.2)
    | both h t =>
      simp only [ordNoLax, Bool.and_eq_true] at hb
      rw [uniOrd]
      split
      · exact ha
      · exact nl_uniBoth (ihp _ ha'.1 hb.1) (ihq _ ha'.2 hb.2)
  | both h t ihh iht =>
    intro b ha hb
    have ha' := ha
    simp only [ordNoLax, Bool.and_eq_true] at ha'
    cases b with
    | none => rw [Total.uni_none_r]; exact ha
    | this => rw [uniOrd]; simpa [ordNoLax] using ha'
    | lax h' t' => simp [ordNoLax] at hb
    | pair p q =>
      simp only [ordNoLax, Bool.and_eq_true] at hb
      rw [uniOrd]
      split
      · exact ha
      · exact nl_uniBoth (ihh _ ha'.1 hb.1) (iht _ ha'.2 hb.2)
    | both h' t' =>
      simp only [ordNoLax, Bool.and_eq_true] at hb
      rw [uniOrd]
      split
      · exact ha
      · exact nl_uniBoth (ihh _ ha'.1 hb.1) (iht _ ha'.2 hb.2)

theorem nl_meetEnd (both : Bool) {a b : NeedOrd} (ha : ordNoLax a = true) (hb : ordNoLax b = true) :
    ordNoLax (meetEnd both a b) = true := by
  have h := nl_consOrd ha hb
  unfold meetEnd
  cases hc : consOrd a b with
  | pair p q => rw [hc] at h; cases both <;> exact h
  | none => rfl
  | this => rfl
  | both _ _ => rfl
  | lax _ _ => rfl

theorem nl_hed {d : NeedOrd} (h : ordNoLax d = true) : ordNoLax (ordHed d) = true := by
  cases d <;> simp_all [ordHed, ordNoLax]

theorem nl_tel {d : NeedOrd} (h : ordNoLax d = true) : ordNoLax (ordTel d) = true := by
  cases d <;> simp_all [ordTel, ordNoLax]

/-- `+lax-out` leaves no `%lax`. -/
theorem nl_laxOut (w : Bool) : ∀ o : NeedOrd, ordNoLax (laxOut w o) = true
  | NeedOrd.none => rfl
  | NeedOrd.this => rfl
  | NeedOrd.lax _ _ => by cases w <;> rfl
  | NeedOrd.pair p q => nl_consOrd (nl_laxOut w p) (nl_laxOut w q)
  | NeedOrd.both h t => nl_uniBoth (nl_laxOut w h) (nl_laxOut w t)

/-- **`+sure-of` gives no `%lax`.** -/
theorem nl_sureOfS {S : Type} [HoonSet S] {ned : NeedOrd} {lok : S} {less : Cape} {s : NeedOrd}
    (h : sureOfS ned lok less = some s) : ordNoLax s = true := by
  unfold sureOfS at h
  cases hi : i12 less (I1.mk ned lok []) with
  | none => rw [hi] at h; cases h
  | some i => rw [hi] at h; cases h; exact nl_laxOut false _

/-- **`+meet-sure` keeps "no `%lax`"** of its second argument (what was in `sure.cache`). -/
theorem nl_meetSure (a : NeedOrd) : ∀ b : NeedOrd, ordNoLax b = true → ordNoLax (meetSure a b) = true := by
  induction a with
  | none => intro b _; cases b <;> rfl
  | this => intro b hb; cases b <;> simp_all [meetSure, ordNoLax]
  | pair p q ihp ihq =>
    intro b hb
    cases b with
    | none => simp [meetSure, ordNoLax]
    | this => simp [meetSure, ordNoLax]
    | lax _ _ => simp [ordNoLax] at hb
    | pair p' q' =>
      simp only [ordNoLax, Bool.and_eq_true] at hb
      simp only [meetSure]
      split
      · exact nl_pair hb.1 hb.2
      · exact nl_meetEnd _ (ihp _ hb.1) (ihq _ hb.2)
    | both p' q' =>
      simp only [ordNoLax, Bool.and_eq_true] at hb
      simp only [meetSure, reduceCtorEq, ite_false]
      exact nl_meetEnd _ (ihp _ hb.1) (ihq _ hb.2)
  | both p q ihp ihq =>
    intro b hb
    cases b with
    | none => simp [meetSure, ordNoLax]
    | this => simp [meetSure, ordNoLax]
    | lax _ _ => simp [ordNoLax] at hb
    | pair p' q' =>
      simp only [ordNoLax, Bool.and_eq_true] at hb
      simp only [meetSure, reduceCtorEq, ite_false]
      exact nl_meetEnd _ (ihp _ hb.1) (ihq _ hb.2)
    | both p' q' =>
      simp only [ordNoLax, Bool.and_eq_true] at hb
      simp only [meetSure]
      split
      · exact nl_both hb.1 hb.2
      · exact nl_meetEnd _ (ihp _ hb.1) (ihq _ hb.2)
  | lax p q ihp ihq =>
    intro b hb
    cases b with
    | none => simp [meetSure, ordNoLax]
    | this => simp [meetSure, ordNoLax]
    | lax _ _ => simp [ordNoLax] at hb
    | pair p' q' =>
      simp only [ordNoLax, Bool.and_eq_true] at hb
      simp only [meetSure, reduceCtorEq, ite_false]
      exact nl_meetEnd _ (ihp _ hb.1) (ihq _ hb.2)
    | both p' q' =>
      simp only [ordNoLax, Bool.and_eq_true] at hb
      simp only [meetSure, reduceCtorEq, ite_false]
      exact nl_meetEnd _ (ihp _ hb.1) (ihq _ hb.2)

/-- The cut of a split by what the call sites hold (`msgCapL`) gives `[%this ~]`, `[%none ~]` or the shape. -/
theorem nl_msgCapL (l : Lore) {r : NeedOrd} (h : ordNoLax r = true) : ordNoLax (msgCapL l r) = true := by
  unfold msgCapL
  split
  · cases r <;> rfl
  · exact h

theorem nl_msgNone (x : NeedOrd) : ∀ less : Lore, ordNoLax x = true → ordNoLax (msgNone x less) = true := by
  induction x with
  | none => intro less _; rfl
  | this => intro less _; rfl
  | lax _ _ => intro _ h; simp [ordNoLax] at h
  | pair p q ihp ihq =>
    intro less h
    simp only [ordNoLax, Bool.and_eq_true] at h
    simp only [msgNone]
    split
    · rfl
    · exact nl_msgCapL _ (nl_consOrd (ihp _ h.1) (ihq _ h.2))
  | both p q ihp ihq =>
    intro less h
    simp only [ordNoLax, Bool.and_eq_true] at h
    simp only [msgNone]
    split
    · rfl
    · exact nl_msgCapL _ (nl_both (ihp _ h.1) (ihq _ h.2))

theorem nl_ite (c : Bool) {x y : NeedOrd} (hx : ordNoLax x = true) (hy : ordNoLax y = true) :
    ordNoLax (if c = true then x else y) = true := by
  cases c
  · exact hy
  · exact hx

theorem nl_msgOne (s : NeedOrd) {d : NeedOrd} (less : Lore) (hd : ordNoLax d = true) :
    ordNoLax (msgOne s d less) = true := by
  unfold msgOne
  split
  · rfl
  · exact nl_msgCapL _ (nl_ite _ (nl_both (nl_msgNone _ _ (nl_hed hd)) (nl_msgNone _ _ (nl_tel hd)))
      (nl_consOrd (nl_msgNone _ _ (nl_hed hd)) (nl_msgNone _ _ (nl_tel hd))))

/-- `+msg-need-ord` where one side is `[%none ~]` or `[%this ~]`. -/
theorem nl_msgOrd_l {a b : NeedOrd} (less : Lore) (ha : a = NeedOrd.none ∨ a = NeedOrd.this)
    (hb : ordNoLax b = true) : ordNoLax (msgOrd a b less) = true := by
  rcases ha with rfl | rfl <;> cases b with
  | none => first
    | (rw [msgOrd.eq_def, ite_eq_left rfl]; rfl)
    | (rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; rfl)
  | this => first
    | (rw [msgOrd.eq_def, ite_eq_left rfl]; rfl)
    | (rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; rfl)
  | lax _ _ => simp [ordNoLax] at hb
  | pair p q => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact nl_msgOne _ less hb
  | both p q => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact nl_msgOne _ less hb

theorem nl_msgOrd_r {a : NeedOrd} (less : Lore) (ha : ordNoLax a = true) :
    ordNoLax (msgOrd a NeedOrd.none less) = true := by
  cases a with
  | none => rw [msgOrd.eq_def, ite_eq_left rfl]; rfl
  | this => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; rfl
  | lax _ _ => simp [ordNoLax] at ha
  | pair p q => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact nl_msgOne _ less ha
  | both p q => rw [msgOrd.eq_def]; simp only [reduceCtorEq, ite_false]; exact nl_msgOne _ less ha

/-- **`+msg-need-ord-kept` keeps "no `%lax`".** -/
theorem nl_msgOrdKept (new : NeedOrd) : ∀ (old : NeedOrd) (less : Lore) (r : NeedOrd),
    ordNoLax new = true → ordNoLax old = true → msgOrdKept new old less = some r → ordNoLax r = true := by
  induction new with
  | none =>
    intro old less r _ ho h
    rw [msgOrdKept.eq_def] at h
    split at h
    · cases h; rfl
    · cases old <;> simp only [reduceCtorEq] at h <;> first
        | (cases h; rfl)
        | (cases h; exact nl_msgOrd_l less (Or.inl rfl) ho)
        | (simp [ordNoLax] at ho)
  | this =>
    intro old less r _ ho h
    rw [msgOrdKept.eq_def] at h
    split at h
    · cases h; rfl
    · cases old <;> simp only [reduceCtorEq] at h <;> first
        | (cases h; rfl)
        | (cases h; exact nl_msgOrd_l less (Or.inr rfl) ho)
        | (cases h; exact nl_msgOrd_r less rfl)
        | (simp [ordNoLax] at ho)
  | lax _ _ => intro _ _ _ hn; simp [ordNoLax] at hn
  | pair p q ihp ihq =>
    intro old less r hn ho h
    have hn' := hn
    simp only [ordNoLax, Bool.and_eq_true] at hn'
    rw [msgOrdKept.eq_def] at h
    split at h
    · cases h; exact hn
    · cases old with
      | none => simp only [reduceCtorEq] at h; cases h; exact nl_msgOrd_r less hn
      | this => simp only [reduceCtorEq] at h; cases h; rfl
      | lax _ _ => simp [ordNoLax] at ho
      | pair p' q' =>
        simp only [ordNoLax, Bool.and_eq_true] at ho
        simp only [reduceCtorEq] at h
        cases h1 : msgOrdKept p p' less.hed with
        | none => rw [h1] at h; cases h
        | some a =>
          cases h2 : msgOrdKept q q' less.tel with
          | none => rw [h1, h2] at h; cases h
          | some b =>
            rw [h1, h2] at h; cases h
            exact nl_consOrd (ihp _ _ _ hn'.1 ho.1 h1) (ihq _ _ _ hn'.2 ho.2 h2)
      | both p' q' =>
        simp only [ordNoLax, Bool.and_eq_true] at ho
        simp only [reduceCtorEq] at h
        cases h1 : msgOrdKept p p' less.hed with
        | none => rw [h1] at h; cases h
        | some a =>
          cases h2 : msgOrdKept q q' less.tel with
          | none => rw [h1, h2] at h; cases h
          | some b =>
            rw [h1, h2] at h; cases h
            exact nl_both (ihp _ _ _ hn'.1 ho.1 h1) (ihq _ _ _ hn'.2 ho.2 h2)
  | both p q ihp ihq =>
    intro old less r hn ho h
    have hn' := hn
    simp only [ordNoLax, Bool.and_eq_true] at hn'
    rw [msgOrdKept.eq_def] at h
    split at h
    · cases h; exact hn
    · cases old with
      | none => simp only [reduceCtorEq] at h; cases h; exact nl_msgOrd_r less hn
      | this => simp only [reduceCtorEq] at h; cases h; rfl
      | lax _ _ => simp [ordNoLax] at ho
      | pair p' q' =>
        simp only [ordNoLax, Bool.and_eq_true] at ho
        simp only [reduceCtorEq] at h
        cases h1 : msgOrdKept p p' less.hed with
        | none => rw [h1] at h; cases h
        | some a =>
          cases h2 : msgOrdKept q q' less.tel with
          | none => rw [h1, h2] at h; cases h
          | some b =>
            rw [h1, h2] at h; cases h
            exact nl_both (ihp _ _ _ hn'.1 ho.1 h1) (ihq _ _ _ hn'.2 ho.2 h2)
      | both p' q' =>
        simp only [ordNoLax, Bool.and_eq_true] at ho
        simp only [reduceCtorEq] at h
        cases h1 : msgOrdKept p p' less.hed with
        | none => rw [h1] at h; cases h
        | some a =>
          cases h2 : msgOrdKept q q' less.tel with
          | none => rw [h1, h2] at h; cases h
          | some b =>
            rw [h1, h2] at h; cases h
            exact nl_both (ihp _ _ _ hn'.1 ho.1 h1) (ihq _ _ _ hn'.2 ho.2 h2)

/-- `+full-ord` makes no `%lax`. -/
theorem nl_fullOrd : ∀ (a : NeedOrd) (f : Cape) (r : NeedOrd), ordNoLax a = true → fullOrd a f = some r →
    ordNoLax r = true := by
  intro a
  induction a with
  | none => intro f r _ h; simp only [fullOrd, Option.some.injEq] at h; subst h; rfl
  | this => intro f r _ h; simp only [fullOrd, Option.some.injEq] at h; subst h; rfl
  | lax a b _ _ => intro f r hn _; simp [ordNoLax] at hn
  | both p q _ _ => intro f r hn h; simp only [fullOrd, Option.some.injEq] at h; subst h; exact hn
  | pair p q ihp ihq =>
    intro f r hn h
    have hn' := hn
    simp only [ordNoLax, Bool.and_eq_true] at hn'
    cases f with
    | cell fh ft =>
      simp only [fullOrd, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [ordNoLax, Bool.and_eq_true]
      exact ⟨ihp _ _ hn'.1 ha, ihq _ _ hn'.2 hb⟩
    | yes =>
      have e : fullOrd (NeedOrd.pair p q) Cape.yes = some (NeedOrd.both p q) := rfl
      rw [e] at h; cases h; exact hn
    | no =>
      have e : fullOrd (NeedOrd.pair p q) Cape.no = some (NeedOrd.both p q) := rfl
      rw [e] at h; cases h; exact hn

/-- **`+held-out` makes no `%lax`.** -/
theorem nl_heldOut : ∀ (n : NeedOrd) (f : Cape) (m : NeedOrd), ordNoLax n = true → heldOut n f = some m →
    ordNoLax m = true := by
  intro n
  induction n with
  | none => intro f m hn h; cases f <;> (simp only [heldOut, Option.some.injEq] at h; subst h; exact hn)
  | this => intro f m hn h; cases f <;> (simp only [heldOut, Option.some.injEq] at h; subst h; exact hn)
  | lax a b _ _ => intro f m hn _; simp [ordNoLax] at hn
  | pair p q ihp ihq =>
    intro f m hn h
    have hn' := hn
    simp only [ordNoLax, Bool.and_eq_true] at hn'
    cases f with
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [ordNoLax, Bool.and_eq_true]
      exact ⟨ihp _ _ hn'.1 ha, ihq _ _ hn'.2 hb⟩
    | yes => simp only [heldOut, Option.some.injEq] at h; subst h; exact hn
    | no => simp only [heldOut, Option.some.injEq] at h; subst h; exact hn
  | both p q ihp ihq =>
    intro f m hn h
    have hn' := hn
    simp only [ordNoLax, Bool.and_eq_true] at hn'
    cases f with
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, a', ha', b, hb, b', hb', rfl⟩ := h
      simp only [ordNoLax, Bool.and_eq_true]
      exact ⟨nl_fullOrd _ _ _ (ihp _ _ hn'.1 ha) ha', nl_fullOrd _ _ _ (ihq _ _ hn'.2 hb) hb'⟩
    | yes => simp only [heldOut, Option.some.injEq] at h; subst h; exact hn
    | no => simp only [heldOut, Option.some.injEq] at h; subst h; exact hn

/-- **`+bake-need-ord` gives no `%lax`** (a `%lax` it cannot drop is its crash). -/
theorem nl_bakeNeedOrd (n : NeedOrd) : ∀ (k : Sock) (r : NeedOrd), bakeNeedOrd n k = some r → ordNoLax r = true := by
  induction n with
  | none =>
    intro k r h
    simp only [bakeNeedOrd] at h
    cases hb : bakeTest (ordFits NeedOrd.none) k with
    | none => rw [hb] at h; cases h
    | some f => rw [hb] at h; cases h; rfl
  | this =>
    intro k r h
    simp only [bakeNeedOrd] at h
    cases hb : bakeTest (ordFits NeedOrd.this) k with
    | none => rw [hb] at h; cases h
    | some f => rw [hb] at h; cases h; cases f <;> rfl
  | lax p q =>
    intro k r h
    simp only [bakeNeedOrd] at h
    cases hb : bakeTest (ordFits (NeedOrd.lax p q)) k with
    | none => rw [hb] at h; cases h
    | some f => rw [hb] at h; cases f <;> cases h; rfl
  | pair p q ihp ihq =>
    intro k r h
    simp only [bakeNeedOrd] at h
    cases hb : bakeTest (ordFits (NeedOrd.pair p q)) k with
    | none => rw [hb] at h; cases h
    | some f =>
      rw [hb] at h
      cases f with
      | true => cases h; rfl
      | false =>
        simp only [Option.bind_some, Bool.false_eq_true, ite_false] at h
        cases h1 : bakeNeedOrd p (So.hed k) with
        | none => rw [h1] at h; cases h
        | some a =>
          cases h2 : bakeNeedOrd q (So.tel k) with
          | none => rw [h1, h2] at h; cases h
          | some b => rw [h1, h2] at h; cases h; exact nl_consOrd (ihp _ _ h1) (ihq _ _ h2)
  | both p q ihp ihq =>
    intro k r h
    simp only [bakeNeedOrd] at h
    cases hb : bakeTest (ordFits (NeedOrd.both p q)) k with
    | none => rw [hb] at h; cases h
    | some f =>
      rw [hb] at h
      cases f with
      | true => cases h; rfl
      | false =>
        simp only [Option.bind_some, Bool.false_eq_true, ite_false] at h
        cases h1 : bakeNeedOrd p (So.hed k) with
        | none => rw [h1] at h; cases h
        | some a =>
          cases h2 : bakeNeedOrd q (So.tel k) with
          | none => rw [h1, h2] at h; cases h
          | some b =>
            rw [h1, h2] at h; cases h
            have hc := nl_consOrd (ihp _ _ h1) (ihq _ _ h2)
            show ordNoLax (match Compiler.consOrd a b with
              | NeedOrd.pair x y => NeedOrd.both x y
              | _ => NeedOrd.this) = true
            cases hcc : Compiler.consOrd a b with
            | pair x y => rw [hcc] at hc; exact hc
            | none => rfl
            | this => rfl
            | both _ _ => rfl
            | lax _ _ => rfl

/-! ## One compile -/

theorem sweepRes_nl {senv : ShapeEnv} {must : Bool} {nm : Nomm} {less : Sock} {r : SweepRes}
    (h : sweepRes senv must nm less hel fre = some r) : ordNoLax r.shape = true ∧ ordNoLax r.sur = true := by
  unfold sweepRes at h
  cases less with
  | void => cases h
  | mk cape k =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨l, st⟩, -, h⟩ := h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨col, -, shape, h3, sur, h4, rfl⟩ := h
    exact ⟨nl_bakeNeedOrd _ _ _ h3, nl_sureOfS h4⟩

/-- `.sur` as `member` keeps it has no `%lax` when what was in `sure.cache` has none. -/
theorem keptSur_nl {done keep : Bool} {was : Option NeedOrd} {sur : NeedOrd}
    (hw : ∀ w, was = some w → ordNoLax w = true) (hs : ordNoLax sur = true) :
    ordNoLax (keptSur done keep was sur) = true := by
  unfold keptSur
  cases was with
  | none => exact hs
  | some w =>
    have h1 := hw w rfl
    have h2 := nl_meetSure sur w h1
    cases keep <;> cases done <;> simp_all

/-- **One compile of a sweep**: the need put into `map-local` and the entry put into `sure.cache` hold no
`%lax`, and the bell has a sock. -/
theorem memberSweep_nl {senv : ShapeEnv} {b : Bell} {nm : Nomm} {must keep : Bool} {was prev : Option NeedOrd}
    {topB : NeedOrd} {o : SweepOut} (h : memberSweep senv b nm hel fre must keep was prev topB = some o)
    (hw : ∀ w, was = some w → ordNoLax w = true) (hp : ∀ p, prev = some p → ordNoLax p = true) :
    ordNoLax o.need = true ∧ ordNoLax o.sur = true ∧ b.less ≠ Sock.void := by
  unfold memberSweep at h
  cases hl : b.less with
  | void => rw [hl] at h; cases h
  | mk cape k =>
    rw [hl] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨h1, h2⟩ := sweepRes_nl hr
    have hk := keptSur_nl (done := false) (keep := keep) hw h2
    cases prev with
    | none =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨h1, hk, fun hh => by cases hh⟩
    | some p =>
      simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
      obtain ⟨np, ⟨kp, hkp, hnp⟩, rfl⟩ := h
      exact ⟨nl_heldOut _ _ _ (nl_msgOrdKept _ _ _ _ h1 (hp p rfl) hkp) hnp, hk, fun hh => by cases hh⟩

theorem memberRes_sur {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock} {r : MemRes LS}
    {st : GenSf TM} (h : memberRes env snd nm less hel fre = some (r, st)) : ordNoLax r.sur = true := by
  unfold memberRes at h
  cases less with
  | void => cases h
  | mk cape k =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨nex, g1⟩, -, h⟩ := h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨⟨nedF, laz, o⟩, g2⟩, -, h⟩ := h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨bak, -, sur, hs, rfl, -⟩ := h
    exact nl_sureOfS hs

/-- `member` returns only at a bell with a sock (`?>  ?=(^ less.b)`, Hoon 4153). -/
theorem memberDone_sock {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (h : memberDone env snd b nm hel fre keep was prev topB = some out) : b.less ≠ Sock.void := by
  intro hv
  unfold memberDone at h
  rw [hv] at h
  cases h

/-- **One compile of the final pass**: the need of the straight and the entry put into `sure.cache` hold no
`%lax`. -/
theorem memberDone_nl {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (h : memberDone env snd b nm hel fre keep was prev topB = some out) (hw : ∀ w, was = some w → ordNoLax w = true) :
    ordNoLax out.str.need = true ∧ ordNoLax out.sur = true := by
  refine ⟨nl_of_total _ (Total.memberDone_noLax h), ?_⟩
  unfold memberDone at h
  cases hl : b.less with
  | void => rw [hl] at h; cases h
  | mk cape k =>
    rw [hl] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨r, st⟩, hr, h⟩ := h
    have hk := keptSur_nl (done := true) (keep := keep) hw (memberRes_sur hr)
    cases prev with
    | none =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨s, -, rfl⟩ := h
      exact hk
    | some p =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨np, -, s, -, rfl⟩ := h
      exact hk

/-! ## The state of the driver -/

theorem get_put {α : Type} (l : Tbl α) (b k : Bell) (v : α) :
    get (put l b v) k = if b = k then some v else get l k := rfl

theorem get_append {α : Type} (l r : Tbl α) (b : Bell) :
    get (l ++ r) b = match get l b with
      | some v => some v
      | Option.none => get r b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : k = b
    · simp only [List.cons_append, get, ite_eq_left hk]
    · simp only [List.cons_append, get, ite_eq_right hk]; exact ih

theorem get_map {α β : Type} (f : α → β) : ∀ (l : Tbl α) (b : Bell),
    get (l.map fun e => (e.1, f e.2)) b = (get l b).map f
  | [], _ => rfl
  | (k, v) :: l, b => by
    by_cases hk : k = b
    · simp only [List.map_cons, get, ite_eq_left hk, Option.map_some]
    · simp only [List.map_cons, get, ite_eq_right hk]; exact get_map f l b

theorem get_filterMap {α : Type} (m : Tbl α) : ∀ (l : List Bell) (b : Bell) (s : α),
    get (l.filterMap fun b => (get m b).map fun s => (b, s)) b = some s → get m b = some s
  | [], _, _, h => by cases h
  | k :: l, b, s, h => by
    cases hk : get m k with
    | none =>
      simp only [List.filterMap_cons, hk, Option.map_none] at h
      exact get_filterMap m l b s h
    | some v =>
      simp only [List.filterMap_cons, hk, Option.map_some, get] at h
      by_cases e : k = b
      · rw [ite_eq_left e] at h; cases h; subst e; exact hk
      · rw [ite_eq_right e] at h; exact get_filterMap m l b s h

/-- A table of needs (`map-local`, `top`, `sure.cache`) with no `%lax`. -/
abbrev TblOK (m : Tbl NeedOrd) : Prop := ∀ b nd, get m b = some nd → ordNoLax nd = true

/-- A table of straights: the need holds no `%lax` and the bell has a sock. -/
abbrev StrOK (m : Tbl (Straight TM)) : Prop :=
  ∀ b s, get m b = some s → ordNoLax s.need = true ∧ b.less ≠ Sock.void

theorem tblOK_nil : TblOK [] := fun _ _ h => by cases h

theorem strOK_nil : StrOK [] := fun _ _ h => by cases h

theorem tblOK_put {m : Tbl NeedOrd} (hm : TblOK m) (b : Bell) {v : NeedOrd} (hv : ordNoLax v = true) :
    TblOK (put m b v) := by
  intro k nd h
  rw [get_put] at h
  by_cases e : b = k
  · rw [ite_eq_left e] at h; cases h; exact hv
  · rw [ite_eq_right e] at h; exact hm k nd h

theorem strOK_put {m : Tbl (Straight TM)} (hm : StrOK m) (b : Bell) {s : Straight TM}
    (h1 : ordNoLax s.need = true) (h2 : b.less ≠ Sock.void) : StrOK (put m b s) := by
  intro k s' h
  rw [get_put] at h
  by_cases e : b = k
  · rw [ite_eq_left e] at h; cases h; subst e; exact ⟨h1, h2⟩
  · rw [ite_eq_right e] at h; exact hm k s' h

theorem strOK_append {l r : Tbl (Straight TM)} (hl : StrOK l) (hr : StrOK r) : StrOK (l ++ r) := by
  intro b s h
  rw [get_append] at h
  cases hg : get l b with
  | none => rw [hg] at h; exact hr b s h
  | some v => rw [hg] at h; simp only [Option.some.injEq] at h; subst h; exact hl b v hg

theorem tblOK_map {fin : Tbl (Straight TM)} (hf : StrOK fin) : TblOK (fin.map fun e => (e.1, e.2.need)) := by
  intro b nd h
  have h' : (get fin b).map (fun s : Straight TM => s.need) = some nd :=
    (get_map (fun s : Straight TM => s.need) fin b).symm.trans h
  simp only [Option.map_eq_some_iff] at h'
  obtain ⟨s, hs, rfl⟩ := h'
  exact (hf b s hs).1

/-- **The invariant of `comp-cache`**: every need of `nary.cache` and every entry of `sure.cache` holds no
`%lax`; every bell of `nary.cache` has a sock. -/
structure CacheOK (c : Cache) : Prop where
  nary : StrOK c.nary
  sure : TblOK c.sure

/-- **The invariant of the state a compile is run in.** -/
structure StOK (scc : List Bell) (ml top : Tbl NeedOrd) (c : Cache) : Prop where
  mem : ∀ b ∈ scc, b.less ≠ Sock.void
  ml : TblOK ml
  top : TblOK top
  c : CacheOK c

abbrev EvOK (e : Ev) : Prop := StOK e.scc e.ml e.top e.c

abbrev LogOK (log : List Ev) : Prop := ∀ e ∈ log, EvOK e

/-- **The fields `nolax` and `bell`** at a state under the invariant. -/
theorem stOK_need {T : Tab} (hT : HotOK T) {scc : List Bell} {ml top : Tbl NeedOrd} {c : Cache}
    (h : StOK scc ml top c) :
    ∀ b ned, needOf T scc ml top c b = some ned → ordNoLax ned = true ∧ b.less ≠ Sock.void := by
  intro b ned hn
  unfold needOf at hn
  cases hh : T.hot b with
  | some nd =>
    rw [hh] at hn
    simp only [Option.some.injEq] at hn
    subst hn
    exact ⟨hT.nolax b nd hh, hT.bell b nd hh⟩
  | none =>
    rw [hh] at hn
    simp only at hn
    by_cases hb : b ∈ scc
    · rw [ite_eq_left hb] at hn
      simp only [Option.some.injEq] at hn
      subst hn
      refine ⟨?_, h.mem b hb⟩
      cases h1 : get ml b with
      | some nd => exact h.ml b nd h1
      | none =>
        cases h2 : get top b with
        | some nd => exact h.top b nd h2
        | none => rfl
    · rw [ite_eq_right hb] at hn
      simp only [Option.map_eq_some_iff] at hn
      obtain ⟨s, hs, rfl⟩ := hn
      exact h.c.nary b s hs

/-- **The field `surNoLax`** at a cache under the invariant. -/
theorem cacheOK_sure {T : Tab} {c : Cache} (hc : CacheOK c) (b : Bell) : sureNoLax (sureOf T c b) = true := by
  rw [sureNoLax_eq]
  unfold sureOf
  split
  · rfl
  · cases h : get c.sure b with
    | none => rfl
    | some s => exact hc.sure b s h

/-! ## The folds -/

theorem foldlM_inv {σ α : Type} (f : σ → α → Option σ) (P : σ → Prop)
    (hf : ∀ s a s', P s → f s a = some s' → P s') :
    ∀ (l : List α) (s s' : σ), P s → l.foldlM f s = some s' → P s'
  | [], s, s', hs, h => by rw [List.foldlM_nil] at h; cases h; exact hs
  | a :: l, s, s', hs, h => by
    rw [List.foldlM_cons] at h
    cases e : f s a with
    | none => rw [e] at h; cases h
    | some s1 => rw [e] at h; exact foldlM_inv f P hf l s1 s' (hf s a s1 hs e) h

theorem foldlM_all {σ α : Type} (f : σ → α → Option σ) (Q : α → Prop) (hf : ∀ s a s', f s a = some s' → Q a) :
    ∀ (l : List α) (s s' : σ), l.foldlM f s = some s' → ∀ a ∈ l, Q a
  | [], _, _, _, a, ha => by cases ha
  | x :: l, s, s', h, a, ha => by
    rw [List.foldlM_cons] at h
    cases e : f s x with
    | none => rw [e] at h; cases h
    | some s1 =>
      rw [e] at h
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hf s a s1 e
      · exact foldlM_all f Q hf l s1 s' h a ha'

theorem sweepMember_ok {T : Tab} {scc : List Bell} {must keep : Bool} {top : Tbl NeedOrd} {b : Bell}
    {ml : Tbl NeedOrd} {c : Cache} {o : SweepOut} {ml' : Tbl NeedOrd} {c' : Cache}
    (h : sweepMember T scc must keep top b ml c = some (o, ml', c')) (hml : TblOK ml) (hc : CacheOK c) :
    TblOK ml' ∧ CacheOK c' := by
  obtain ⟨nm, mi, o', -, -, ho, he⟩ := sweepMember_some.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨h1, h2, -⟩ := memberSweep_nl ho (fun w hw => hc.sure b w hw) (fun p hp => hml b p hp)
  exact ⟨tblOK_put hml b h1, ⟨hc.nary, tblOK_put hc.sure b h2⟩⟩

theorem doneMember_sock {T : Tab} {scc : List Bell} {keep : Bool} {b : Bell} {ml : Tbl NeedOrd} {c : Cache}
    {r : MemOut TM × Tbl NeedOrd × Cache} (h : doneMember T scc keep b ml c = some r) : b.less ≠ Sock.void := by
  obtain ⟨nm, mi, o', -, -, ho, -⟩ := doneMember_some.mp h
  exact memberDone_sock ho

theorem doneMember_ok {T : Tab} {scc : List Bell} {keep : Bool} {b : Bell} {ml : Tbl NeedOrd} {c : Cache}
    {o : MemOut TM} {ml' : Tbl NeedOrd} {c' : Cache}
    (h : doneMember T scc keep b ml c = some (o, ml', c')) (hml : TblOK ml) (hc : CacheOK c) :
    TblOK ml' ∧ CacheOK c' ∧ ordNoLax o.str.need = true := by
  obtain ⟨nm, mi, o', -, -, ho, he⟩ := doneMember_some.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨h1, h2⟩ := memberDone_nl ho (fun w hw => hc.sure b w hw)
  exact ⟨tblOK_put hml b h1, ⟨hc.nary, tblOK_put hc.sure b h2⟩, h1⟩

/-- The invariant of the state of a sweep. -/
abbrev SwOK (x : SwSt) : Prop := TblOK x.1 ∧ CacheOK x.2.1 ∧ LogOK x.2.2

/-- The invariant of the state of the final pass. -/
abbrev FinOK (x : FinSt) : Prop := TblOK x.1 ∧ StrOK x.2.1 ∧ CacheOK x.2.2.1 ∧ LogOK x.2.2.2

/-- What a `%may` sweep puts into `top` has no `%lax`: the new need, or its union with the one `top` had. -/
theorem nl_mayPut {top : Tbl NeedOrd} (ht : TblOK top) (b : Bell) {new : NeedOrd} (hn : ordNoLax new = true) :
    ordNoLax (mayPut top b new) = true := by
  unfold mayPut
  cases hg : get top b with
  | none => exact hn
  | some old => exact nl_uniOrd _ _ (ht b old hg) hn

/-- One member of a `%may` sweep keeps `top` and the cache without `%lax` (the compile reads an empty
`map-local`). -/
theorem mayOne_tok {T : Tab} {scc : List Bell} (x : SwSt) (b : Bell) (x' : SwSt)
    (hx : TblOK x.1 ∧ CacheOK x.2.1) (h : mayOne T scc x b = some x') : TblOK x'.1 ∧ CacheOK x'.2.1 := by
  unfold mayOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  obtain ⟨nm, mi, o', -, -, ho, he⟩ := sweepMember_some.mp hs
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  obtain ⟨h1, h2, -⟩ := memberSweep_nl ho (fun w hw => hx.2.sure b w hw) (fun p hp => by cases hp)
  exact ⟨tblOK_put hx.1 b (nl_mayPut hx.1 b h1), ⟨hx.2.nary, tblOK_put hx.2.sure b h2⟩⟩

theorem mayOne_ok {T : Tab} {scc : List Bell} (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (x : SwSt) (b : Bell)
    (x' : SwSt) (hx : SwOK x) (h : mayOne T scc x b = some x') : SwOK x' := by
  obtain ⟨h1, h2⟩ := mayOne_tok x b x' ⟨hx.1, hx.2.1⟩ h
  unfold mayOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  refine ⟨h1, h2, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨hmem, tblOK_nil, hx.1, hx.2.1⟩
  · exact hx.2.2 e he

theorem sweepOne_ok {T : Tab} {scc : List Bell} {top : Tbl NeedOrd} (hmem : ∀ b ∈ scc, b.less ≠ Sock.void)
    (htop : TblOK top) (x : Tick × SwSt) (b : Bell) (x' : Tick × SwSt) (hx : SwOK x.2)
    (h : sweepOne T scc top x b = some x') : SwOK x'.2 := by
  unfold sweepOne at h
  cases hr : get x.1.ran b with
  | none =>
    simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := sweepMember_ok hs hx.1 hx.2.1
    refine ⟨h1, h2, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hmem, hx.1, htop, hx.2.1⟩
    · exact hx.2.2 e he
  | some r =>
    cases hd : ((kids T scc b).any fun k => decide (r ≤ (get x.1.chg k).getD 0)) with
    | false => simp only [hr, hd, Bool.not_false, ite_true] at h; cases h; exact hx
    | true =>
      simp only [hr, hd, Bool.not_true, Bool.false_eq_true, ite_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
      obtain ⟨h1, h2⟩ := sweepMember_ok hs hx.1 hx.2.1
      refine ⟨h1, h2, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hmem, hx.1, htop, hx.2.1⟩
      · exact hx.2.2 e he

theorem sweepLoop_ok {T : Tab} {scc order : List Bell} {top : Tbl NeedOrd}
    (hmem : ∀ b ∈ scc, b.less ≠ Sock.void) (htop : TblOK top) :
    ∀ (k : Nat) (st : Tick) (x x' : SwSt), SwOK x → sweepLoop T scc order top k st x = some x' → SwOK x'
  | 0, _, _, _, _, h => by cases h
  | k + 1, st, x, x', hx, h => by
    simp only [sweepLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr' : SwOK r.2 := foldlM_inv (sweepOne T scc top) (fun y => SwOK y.2)
      (fun s a s' hs hh => sweepOne_ok hmem htop s a s' hs hh) order (st, x) r hx hr
    by_cases ha : (!r.1.any) = true
    · rw [ite_eq_left ha] at h; cases h; exact hx
    · rw [ite_eq_right ha] at h; exact sweepLoop_ok hmem htop k _ r.2 x' hr' h

theorem finalOne_ok {T : Tab} {scc : List Bell} {keep : Bool} (hmem : ∀ b ∈ scc, b.less ≠ Sock.void)
    (x : FinSt) (b : Bell) (x' : FinSt) (hx : FinOK x) (h : finalOne T scc keep x b = some x') : FinOK x' := by
  unfold finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := doneMember_ok hs hx.1 hx.2.2.1
  refine ⟨h1, strOK_put hx.2.1 b h3 (doneMember_sock hs), h2, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨hmem, hx.1, tblOK_nil, hx.2.2.1⟩
  · exact hx.2.2.2 e he

theorem finalOne_mem {T : Tab} {scc : List Bell} {keep : Bool} {x : FinSt} {b : Bell} {x' : FinSt}
    (h : finalOne T scc keep x b = some x') : b.less ≠ Sock.void := by
  unfold finalOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨r, hs, -⟩ := h
  exact doneMember_sock hs

/-- **The final pass compiles every member**: where it returned, every member of the SCC has a sock. -/
theorem final_mem {T : Tab} {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c : Cache} {log : List Ev}
    {r : Tbl (Straight TM) × Cache × List Ev} (h : final T scc keep ml c log = some r) :
    ∀ b ∈ scc, b.less ≠ Sock.void := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hf, -⟩ := h
  exact foldlM_all (finalOne T scc keep) (fun b => b.less ≠ Sock.void) (fun _ _ _ hh => finalOne_mem hh) scc _ _ hf

theorem final_ok {T : Tab} {scc : List Bell} {keep : Bool} {ml : Tbl NeedOrd} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hmem : ∀ b ∈ scc, b.less ≠ Sock.void)
    (hml : TblOK ml) (hc : CacheOK c) (hl : LogOK log) (h : final T scc keep ml c log = some (fin, c', log')) :
    StrOK fin ∧ CacheOK c' ∧ LogOK log' := by
  unfold final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml1, fin1, c1, log1⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hh : FinOK (ml1, fin1, c1, log1) := foldlM_inv (finalOne T scc keep) FinOK
    (fun s a s' hs hh => finalOne_ok hmem s a s' hs hh) scc _ _ ⟨hml, strOK_nil, hc, hl⟩ hf
  exact ⟨hh.2.1, ⟨strOK_append hh.2.1 hh.2.2.1.nary, hh.2.2.1.sure⟩, hh.2.2.2⟩

/-- Every member of an SCC that `+compile-scc-in` returned on has a sock. -/
theorem compileScc_mem {T : Tab} {fuel : Nat} {scc order : List Bell} {c : Cache} {log : List Ev}
    {r : Tbl (Straight TM) × Cache × List Ev} (hc : CacheOK c)
    (h : compileScc T fuel scc order c log = some r) : ∀ b ∈ scc, b.less ≠ Sock.void := by
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · intro b hb
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall b hb)
    exact (hc.nary b s hs).2
  · rw [ite_eq_right hall] at h
    by_cases hal : alone T scc = true
    · rw [ite_eq_left hal] at h; exact final_mem h
    · rw [ite_eq_right hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, -, x, -, hf⟩ := h
      exact final_mem hf

/-- **`+compile-scc-in` keeps the invariant**, and every compile it ran was run in a state under it. -/
theorem compileScc_ok {T : Tab} {fuel : Nat} {scc order : List Bell} {c : Cache} {log : List Ev}
    {fin : Tbl (Straight TM)} {c' : Cache} {log' : List Ev} (hc : CacheOK c) (hl : LogOK log)
    (h : compileScc T fuel scc order c log = some (fin, c', log')) : StrOK fin ∧ CacheOK c' ∧ LogOK log' := by
  have hmem := compileScc_mem hc h
  unfold compileScc at h
  by_cases hall : (scc.all fun b => (get c.nary b).isSome) = true
  · rw [ite_eq_left hall] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun b s hg => hc.nary b s (get_filterMap _ scc b s hg), hc, hl⟩
  · rw [ite_eq_right hall] at h
    by_cases hal : alone T scc = true
    · rw [ite_eq_left hal] at h; exact final_ok hmem tblOK_nil hc hl h
    · rw [ite_eq_right hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have h1 : SwOK m := foldlM_inv (mayOne T scc) SwOK (fun s a s' hs hh => mayOne_ok hmem s a s' hs hh)
        (order ++ order) _ m ⟨tblOK_nil, hc, hl⟩ hm
      have h2 : SwOK x := sweepLoop_ok hmem h1.1 fuel _ ([], m.2.1, m.2.2) x ⟨tblOK_nil, h1.2.1, h1.2.2⟩ hx
      exact final_ok hmem h2.1 h2.2.1 h2.2.2 hf

theorem compileAll_ok {T : Tab} {fuel : Nat} : ∀ (l : List (List Bell × List Bell)) (c : Cache) (log : List Ev)
    (c' : Cache) (log' : List Ev), CacheOK c → LogOK log → compileAll T fuel l c log = some (c', log') →
    CacheOK c' ∧ LogOK log'
  | [], c, log, c', log', hc, hl, h => by
    simp only [compileAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc, hl⟩
  | (scc, order) :: l, c, log, c', log', hc, hl, h => by
    simp only [compileAll, Option.bind_eq_some_iff] at h
    obtain ⟨⟨fin, c1, log1⟩, h1, h2⟩ := h
    obtain ⟨-, hc1, hl1⟩ := compileScc_ok hc hl h1
    exact compileAll_ok l c1 log1 c' log' hc1 hl1 h2

theorem compileUnary_ok {T : Tab} {fuel : Nat} {scc order : List Bell} {func : Bell} {c : Cache} {log : List Ev}
    {s : Straight TM} {c' : Cache} {log' : List Ev} (hc : CacheOK c) (hl : LogOK log)
    (h : compileUnary T fuel scc order func c log = some (s, c', log')) : CacheOK c' ∧ LogOK log' := by
  unfold compileUnary at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨fin, c1, log1⟩, h1, nm, -, h⟩ := h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨s', -, -, rfl, rfl⟩ := h
  have hmem := compileScc_mem hc h1
  obtain ⟨hf, hc1, hl1⟩ := compileScc_ok hc hl h1
  refine ⟨hc1, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨hmem, tblOK_map hf, tblOK_nil, hc1⟩
  · exact hl1 e he

end Drv
end Formalization.SkaModel.RunSpec
