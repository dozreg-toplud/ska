import lemmas.Ska.CompGenPass
import lemmas.Ska.CompGenLeapPark
import lemmas.Ska.CompGenSixNone

/-!
# The fill of `+leap`'s `by`s from the subject (track B31)

B30's notes 7.2.  `+lazy-leap` at a part `(p, s)` of `+pass-both` cuts a sure need `w` of the product
`y` at `p` (`+need-cut`): the part `don` at `p` goes to `by` as the need `+need-from s don` of the
subject `x` (with the looks under `p` moved under `s`, `+leap-lok`), the rest `rec` stays.  Where the
product at `p` is the subject at `s` (`passBoth_mink`), the registers that `by` fills from the subject
are those the part of `w` asks of the product:

* `needSem_needCut`: a clean need holds (fits) on `y` exactly when the rest does and the noun at `p`
  holds (fits) `don` (or `don` is `%none`); `needCut_rec_of_none`: with `don` `%none` the rest is the
  need;
* `looks_leapLok`: the looks of `w` exist on `y` exactly when the rest's do on `y` and `by`'s on `x`
  (`llF_lr`: a look not under `p` stays);
* **`lzS_sem`**: `w` holds (fits) on `y` exactly when the rest holds (fits) on `y` and `by` on `x`;
  so `LeapSem` of holds and fits at every part (`leapSem_sure`);
* **`leap_parkFill`**: at the parked goal `[bunt ~ [o ofSure u]]`, on a subject of the `%6`'s `P`
  whose `+mink` returns `y`, `u` holds (fits) on `y` exactly when the rest's need at `o` holds
  (fits) on `y` and every `by`'s on the subject (`leap_parkAt` at `SureOn`).

`NeedSem` / `SureOn` take holds (`some regs`) and fits (`none`) as one semantics.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **Holds (`some regs`) or fits (`none`)** of a need. -/
def NeedSem : Option (Map (Option Noun)) → Need → Noun → Prop
  | Option.none => Fits
  | some regs => fun ned n => HoldsN ned regs n

/-- **Holds or fits of a sure need**: `HoldsS` at `some regs`, `FitsS` at `none`. -/
def SureOn (oo : Option (Map (Option Noun))) (s : Sure S) (n : Noun) : Prop := NeedSem oo s.ned n ∧ Looks s.lok n

theorem sureOn_some (regs : Map (Option Noun)) (s : Sure S) (n : Noun) : SureOn (some regs) s n ↔ HoldsS s regs n :=
  Iff.rfl

theorem sureOn_none (s : Sure S) (n : Noun) : SureOn (Map := Map) Option.none s n ↔ FitsS s n := Iff.rfl

theorem needSem_none (oo : Option (Map (Option Noun))) (n : Noun) : NeedSem oo Need.none n := by
  cases oo <;> trivial

theorem needSem_pair (oo : Option (Map (Option Noun))) (p q : Need) (n : Noun) :
    NeedSem oo (Need.pair p q) n ↔ ∃ h t, n = C h t ∧ NeedSem oo p h ∧ NeedSem oo q t := by
  cases n with
  | atom => cases oo <;> exact ⟨fun h => h.elim, fun ⟨_, _, e, _⟩ => by cases e⟩
  | cell h t => cases oo <;> exact ⟨fun hn => ⟨h, t, rfl, hn⟩, fun ⟨_, _, e, hn⟩ => by cases e; exact hn⟩

theorem needSem_consNeed (oo : Option (Map (Option Noun))) (c q : Need) (h t : Noun) :
    NeedSem oo (consNeed c q) (C h t) ↔ NeedSem oo c h ∧ NeedSem oo q t := by
  unfold consNeed
  split
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨fun _ => ⟨needSem_none oo h, needSem_none oo t⟩, fun _ => needSem_none oo _⟩
  · rw [needSem_pair]
    exact ⟨fun ⟨_, _, e, a, b⟩ => by cases e; exact ⟨a, b⟩, fun ⟨a, b⟩ => ⟨h, t, rfl, a, b⟩⟩

theorem needSem_fromPath (oo : Option (Map (Option Noun))) (ned : Need) {axe : Nat} (ha : 1 ≤ axe) (x : Noun) :
    NeedSem oo (fromPath ned axe) x ↔ ∃ z, slot? axe x = some z ∧ NeedSem oo ned z := by
  cases oo with
  | none => exact fits_fromPath ned axe ha x
  | some regs => exact holds_fromPath ned regs axe ha x

theorem needCut_one (ned : Need) : needCut 1 ned = some (some (ned, Need.none)) := by
  cases ned <;> simp [needCut]

/-- **With nothing at the axis, the rest is the need** (a clean need). -/
theorem needCut_rec_of_none : ∀ (ned : Need) (axe : Nat) {rec : Need}, Clean ned →
    needCut axe ned = some (some (Need.none, rec)) → rec = ned
  | Need.none, axe, rec, _, h => by
    simp only [needCut, ite_self, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | Need.this r, axe, rec, _, h => by
    simp only [needCut] at h; split at h <;> simp at h
  | Need.both r a b, axe, rec, _, h => by
    simp only [needCut] at h; split at h <;> simp at h
  | Need.pair p q, axe, rec, hc, h => by
    obtain ⟨hpq, cp, cq⟩ := hc
    simp only [needCut] at h
    split at h
    · simp at h
    split at h
    · cases h
    split at h
    · obtain ⟨k, hk, hk'⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | none => cases hk'
      | some e =>
        obtain ⟨d, c⟩ := e
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
        obtain ⟨rfl, rfl⟩ := hk'
        rw [needCut_rec_of_none p _ cp hk]
        unfold consNeed; rw [if_neg hpq]
    · obtain ⟨k, hk, hk'⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | none => cases hk'
      | some e =>
        obtain ⟨d, c⟩ := e
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
        obtain ⟨rfl, rfl⟩ := hk'
        rw [needCut_rec_of_none q _ cq hk]
        unfold consNeed; rw [if_neg hpq]

/-- **`+need-cut` meant**: a clean need holds (fits) on `y` exactly when the rest does and the noun at
`axe` holds (fits) the part (or the part is `%none`). -/
theorem needSem_needCut (oo : Option (Map (Option Noun))) : ∀ (ned : Need) (axe : Nat) {don rec : Need} {y : Noun},
    1 ≤ axe → Clean ned → needCut axe ned = some (some (don, rec)) →
    (NeedSem oo ned y ↔ NeedSem oo rec y ∧ (don = Need.none ∨ ∃ z, slot? axe y = some z ∧ NeedSem oo don z))
  | ned, axe, don, rec, y, ha, hc, h => by
    by_cases a1 : axe = 1
    · subst a1
      rw [needCut_one] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Option.some.inj h)).symm
      refine ⟨fun hn => ⟨needSem_none oo y, Or.inr ⟨y, slot?_one y, hn⟩⟩, fun ⟨_, hd⟩ => ?_⟩
      rcases hd with rfl | ⟨z, hz, hn⟩
      · exact needSem_none oo y
      · rw [slot?_one] at hz; cases hz; exact hn
    have a2 : 2 ≤ axe := by omega
    match ned, hc, h with
    | Need.none, _, h =>
      simp only [needCut, ite_self, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ => ⟨needSem_none oo y, Or.inl rfl⟩, fun _ => needSem_none oo y⟩
    | Need.this r, _, h => simp [needCut, a1] at h
    | Need.both r a b, _, h => simp [needCut, a1] at h
    | Need.pair p q, hc, h =>
      obtain ⟨hpq, cp, cq⟩ := hc
      simp only [needCut, a1, show axe ≠ 0 by omega, if_false] at h
      have hm := mas_pos axe a2
      by_cases c2 : cap axe = 2
      · rw [if_pos c2] at h
        obtain ⟨k, hk, hk'⟩ := Option.map_eq_some_iff.mp h
        cases k with
        | none => cases hk'
        | some e =>
          obtain ⟨d, c⟩ := e
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
          obtain ⟨rfl, rfl⟩ := hk'
          have IH := fun (h' : Noun) => needSem_needCut oo p (mas axe) (y := h') hm cp hk
          rw [needSem_pair]
          constructor
          · rintro ⟨h', t', rfl, hp, hq⟩
            obtain ⟨hc', hd⟩ := (IH h').1 hp
            refine ⟨(needSem_consNeed oo c q h' t').2 ⟨hc', hq⟩, hd.imp id fun ⟨z, hz, hn⟩ => ⟨z, ?_, hn⟩⟩
            rw [slot?_cap a2]; simp [c2, hz]
          · rintro ⟨hr, hd⟩
            rcases hd with rfl | ⟨z, hz, hn⟩
            · rw [needCut_rec_of_none p _ cp hk] at hr
              have e : consNeed p q = Need.pair p q := by unfold consNeed; rw [if_neg hpq]
              rw [e] at hr
              exact (needSem_pair oo p q y).1 hr
            · rw [slot?_cap a2] at hz
              cases y with
              | atom => simp at hz
              | cell h' t' =>
                simp only [c2, if_true] at hz
                obtain ⟨hc', hq⟩ := (needSem_consNeed oo c q h' t').1 hr
                exact ⟨h', t', rfl, (IH h').2 ⟨hc', Or.inr ⟨z, hz, hn⟩⟩, hq⟩
      · rw [if_neg c2] at h
        obtain ⟨k, hk, hk'⟩ := Option.map_eq_some_iff.mp h
        cases k with
        | none => cases hk'
        | some e =>
          obtain ⟨d, c⟩ := e
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
          obtain ⟨rfl, rfl⟩ := hk'
          have IH := fun (t' : Noun) => needSem_needCut oo q (mas axe) (y := t') hm cq hk
          rw [needSem_pair]
          constructor
          · rintro ⟨h', t', rfl, hp, hq⟩
            obtain ⟨hc', hd⟩ := (IH t').1 hq
            refine ⟨(needSem_consNeed oo p c h' t').2 ⟨hp, hc'⟩, hd.imp id fun ⟨z, hz, hn⟩ => ⟨z, ?_, hn⟩⟩
            rw [slot?_cap a2]; simp [c2, hz]
          · rintro ⟨hr, hd⟩
            rcases hd with rfl | ⟨z, hz, hn⟩
            · rw [needCut_rec_of_none q _ cq hk] at hr
              have e : consNeed p q = Need.pair p q := by unfold consNeed; rw [if_neg hpq]
              rw [e] at hr
              exact (needSem_pair oo p q y).1 hr
            · rw [slot?_cap a2] at hz
              cases y with
              | atom => simp at hz
              | cell h' t' =>
                simp only [c2, if_false] at hz
                obtain ⟨hp, hc'⟩ := (needSem_consNeed oo p c h' t').1 hr
                exact ⟨h', t', rfl, hp, (IH t').2 ⟨hc', Or.inr ⟨z, hz, hn⟩⟩⟩

/-- The fold of `+leap-lok` keeps the rest's looks it starts with and puts every look not under `p`
there. -/
theorem llF_lr (p s : Nat) : ∀ (l : List Nat) (b0 r0 lb lr : S), l.foldl (llF p s) (some (b0, r0)) = some (lb, lr) →
    (∀ z ∈ HoonSet.toList r0, z ∈ HoonSet.toList lr) ∧ ∀ a ∈ l, gep p a = some Option.none → a ∈ HoonSet.toList lr
  | [], b0, r0, lb, lr, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun z hz => hz, by simp⟩
  | a :: l, b0, r0, lb, lr, h => by
    rw [List.foldl_cons, llF_some] at h
    cases eg : gep p a with
    | none => rw [eg, Option.map_none, llF_fold_none] at h; cases h
    | some d =>
      rw [eg, Option.map_some] at h
      cases d with
      | none =>
        obtain ⟨m, c⟩ := llF_lr p s l b0 (HoonSet.put r0 a) lb lr h
        refine ⟨fun z hz => m z ((HoonSet.mem_put _ _ _).2 (Or.inr hz)), fun x hx e => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact m x ((HoonSet.mem_put _ _ _).2 (Or.inl rfl))
        · exact c x hx e
      | some d =>
        obtain ⟨m, c⟩ := llF_lr p s l (HoonSet.put b0 (Hoon.pegF s d)) r0 lb lr h
        refine ⟨m, fun x hx e => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [eg] at e; cases e
        · exact c x hx e

/-- **`+leap-lok` meant**: where the product at `p` is the subject at `s`, the looks exist on the
product exactly when the rest's do on the product and `by`'s on the subject. -/
theorem looks_leapLok {p s : Nat} {lok lb lr : S} (h : leapLok p s lok = some (lb, lr)) (hs : 1 ≤ s) {x y : Noun}
    (hxy : slot? p y = slot? s x) : Looks lok y ↔ Looks lr y ∧ Looks lb x := by
  obtain ⟨g, -, rs, bs, bc⟩ := leapLok_spec h
  have lr' := (llF_lr (S := S) p s _ _ _ _ _ (by rw [← leapLok_fold]; exact h)).2
  have key : ∀ a d, gep p a = some (some d) → slot? a y = slot? (Hoon.pegF s d) x := by
    intro a d e
    obtain ⟨h1, h2, h3, -⟩ := gep_some e
    rw [h3, Hoon.slot_pegF p h1 y d h2, hxy, ← Hoon.slot_pegF s hs x d h2]
  constructor
  · intro hl
    refine ⟨fun a ha => hl a (rs a ha), fun b hb => ?_⟩
    obtain ⟨a, ha, d, e, rfl⟩ := bs b hb
    rw [← key a d e]; exact hl a ha
  · rintro ⟨hr, hb⟩ a ha
    cases e : gep p a with
    | none => exact absurd e (g a ha)
    | some o =>
      cases o with
      | none => exact hr a (lr' a ha e)
      | some d => rw [key a d e]; exact hb _ (bc a ha d e)

/-- **One cut of `+lazy-leap`, meant**: where the product `y` at `p` is the subject `x` at `s`, a clean
sure need holds (fits) on `y` exactly when the rest holds (fits) on `y` and `by` on `x`. -/
theorem lzS_sem {p s : Nat} (hp : 1 ≤ p) (hs : 1 ≤ s) {sur sb sr : Sure S} {cut : Option (Need × Need)}
    (hcl : Clean sur.ned) (hc : needCut p sur.ned = some cut) (hz : lzS p s sur cut = some (sb, sr))
    {x y : Noun} (hxy : slot? p y = slot? s x) (oo : Option (Map (Option Noun))) :
    SureOn oo sur y ↔ SureOn oo sr y ∧ SureOn oo sb x := by
  cases cut with
  | none =>
    simp only [lzS, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨fun h => ⟨h, needSem_none oo x, looks_small small_empty x⟩, fun h => h.1⟩
  | some dr =>
    obtain ⟨don, rec⟩ := dr
    simp only [lzS] at hz
    obtain ⟨⟨lb, lr⟩, hl, hz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨nf, hnf, hz⟩ := Option.map_eq_some_iff.mp hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    have N := needSem_needCut oo sur.ned p (y := y) hp hcl hc
    have Lk := looks_leapLok hl hs hxy
    have F : NeedSem oo nf x ↔ (don = Need.none ∨ ∃ z, slot? p y = some z ∧ NeedSem oo don z) := by
      unfold needFrom at hnf
      by_cases hd : don = Need.none
      · rw [if_pos hd] at hnf
        obtain rfl := Option.some.inj hnf
        subst hd
        exact ⟨fun _ => Or.inl rfl, fun _ => needSem_none oo x⟩
      · rw [if_neg hd, if_neg (by omega)] at hnf
        obtain rfl := Option.some.inj hnf
        rw [needSem_fromPath oo don hs x, hxy]
        exact ⟨Or.inr, fun h => h.resolve_left hd⟩
    simp only [SureOn]
    rw [N, F, Lk]
    exact ⟨fun ⟨⟨a, d⟩, b, c⟩ => ⟨⟨a, b⟩, d, c⟩, fun ⟨⟨a, b⟩, d, c⟩ => ⟨⟨a, d⟩, b, c⟩⟩

/-- **Holds and fits follow `+leap`'s cuts** at parts with no axis `0` where the product `y` at `p` is
the subject `x` at `s`. -/
theorem leapSem_sure (oo : Option (Map (Option Noun))) {pas : List (Nat × Nat)} (hpos : Compiler.PosL pas)
    {x y : Noun} (hxy : ∀ e ∈ pas, slot? e.1 y = slot? e.2 x) : LeapSem (SureOn (S := S) oo) pas x y where
  cut e he w wb wr cut hc hcut hz :=
    lzS_sem (by have := (hpos e he).1; omega) (by have := (hpos e he).2; omega) hc hcut hz (hxy e he) oo
  empty w n he := by
    simp only [lazyEmpty, ofSure, Bool.and_eq_true] at he
    have e : w.ned = Need.none := of_decide_eq_true he.1.1.1
    exact ⟨by rw [e]; exact needSem_none oo n, looks_small he.1.1.2 n⟩

/-- **The fill of the `by`s at the parked goal** (B30's notes 7.2): a `%6` `[6 c a b]` annotated as `f`
on `P`, a `+leap` at `[bunt ~ [o ofSure u]]` (`u` clean) with the rest `rest` and the `by`s `bys`: on a
subject `x` of `P` where `+mink` on `f` returns `y`, `u` holds (fits) on `y` exactly when the rest's need
at `o` holds (fits) on `y` and every `by`'s need at `o` on `x` (`passBoth_mink`, `leap_parkAt`). -/
theorem leap_parkFill {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) {P : Noun → Prop} {f : Noun}
    {c a b : Nomm} (hA : Annot lib code P f (Nomm.n6 c a b)) {o : Nat} {u : Sure S} {rest : Lazy S}
    {bys : List (Lazy S)} (h : leap (mk Sure.bunt [] [(o, ofSure u)]) a b = some (some (rest, bys)))
    (hcl : Clean u.ned) {x gul : Noun} {tm : Trace} {y : Noun} (hx : P x) (hm : Mink lib gul tm x f (Tone.zero y))
    (oo : Option (Map (Option Noun))) :
    ParkAt o rest ∧ (∀ z ∈ bys, ∃ d : Sure S, z = mk Sure.bunt [] [(o, ofSure d)]) ∧
      (SureOn oo u y ↔ SureOn oo (parkSure rest) y ∧ ∀ z ∈ bys, SureOn oo (parkSure z) x) := by
  obtain ⟨Pr, Pb, -, Fi⟩ := leap_parkAt h (SureOn oo) x y
  refine ⟨Pr, Pb, ?_⟩
  have h0 : Bake.NoAx0 (Nomm.n6 c a b) := annot_noAx0 hA
  obtain ⟨pas, hp, hpos⟩ := passN_posL _ h0
  exact Fi pas hp (leapSem_sure oo hpos (passBoth_mink hok hA hp x gul tm y hx hm)) hcl


/-! ## The leap step of `sixNextLC` -/

/-- **A `%6` step that neither `+kerf`s, takes phase S, nor forks is a leap** (track B31; B30's notes
7.3): `+leap` finds the rest and the `by`s, the rest runs at one less fuel, then `copyAll` copies the
`by`s.  At the parked goal (`Glue.ParkSix`'s runs, `sixNextLC` at fuel `3`) the rest is parked again or
entry-free and the `by`s are filled from the subject (`leap_parkFill`). -/
theorem sixNextLC_leapStep [HoonMapKeys Map] {cod : Bell → Option Bool}
    {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)} {p q r : Nomm} {fuel : Nat} {L : Lazy S} {th : Jmp}
    {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (h : sixNextLC cod rp rq rr p q r (fuel + 1) L th region g0 = some (nex, g1))
    (hK : ¬ KerfStep L q r) (hS : ¬ SimpleStep L q r) (hF : ¬ ForkStep L q r) :
    ∃ (rest : Lazy S) (bys : List (Lazy S)) (nex' : NextL S) (g' : Gen Map),
      leap L q r = some (some (rest, bys)) ∧
      sixNextLC cod rp rq rr p q r fuel rest th region g0 = some (nex', g') ∧ copyAll nex' bys g' = some (nex, g1) := by
  cases hl : leap L q r with
  | none => simp only [sixNextLC, hl] at h; cases h
  | some o =>
    cases o with
    | some rb =>
      obtain ⟨rest, bys⟩ := rb
      simp only [sixNextLC, hl] at h
      obtain ⟨nex', g', h1, h2⟩ := bind_some h
      exact ⟨rest, bys, nex', g', rfl, h1, h2⟩
    | none =>
      by_cases hne : noneEquivalentL (mk Sure.bunt L.fork L.bond) = true
      · exact absurd ⟨hl, hne⟩ hS
      · have hne' : noneEquivalentL (mk Sure.bunt L.fork L.bond) = false := by simpa using hne
        by_cases hc : ((whole q && whole r) || thisOnly L || lazyBig (softLess noSoft L) ||
            softFork noSoft (fun _ => false) L) = true
        · exact absurd ⟨hl, hne', hc⟩ hK
        · exact absurd ⟨hl, hne', by simpa using hc⟩ hF

#check @sixNextLC_leapStep

#check @NeedSem
#check @SureOn
#check @sureOn_some
#check @sureOn_none
#check @needSem_none
#check @needSem_pair
#check @needSem_consNeed
#check @needSem_fromPath
#check @needCut_one
#check @needCut_rec_of_none
#check @needSem_needCut
#check @llF_lr
#check @looks_leapLok
#check @lzS_sem
#check @leapSem_sure
#check @leap_parkFill
#print axioms lzS_sem
#print axioms leap_parkFill

end Comp
end SkaModel
end Formalization
