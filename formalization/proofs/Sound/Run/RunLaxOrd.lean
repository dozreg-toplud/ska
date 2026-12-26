import proofs.Sound.Run.RunLerfGate

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The pure laws of the lax join: `+lay-of`, `+lax-ord`, `+need-ord-alloc-regs`

`+lerf` asks the product of a fork for ONE need, `(lax-ord (lazy-want laz) (lay-of q %p)
(lay-of r %p))`, with new registers.  Here is what the law of `+lerf` reads off it.

* `law_layOf`: **law L3** (`lawLayOf` of `LawsSix.lean`), with no premise: the product of a formula fits the lay
  that `+lay-of` gives it, on a subject that fits the lay of the subject.
* `laxOrd_cases`: the cases of `+lax-ord`.  `laxOrd_all`: by induction on the size of the shape, the shape that
  `+lax-ord` gives has no pair inside a `%lax` part ((LAXIN), as `laxInO`), and a noun that fits the lay of
  either branch has the parts that the shape names.  `law_laxOrd`: **law L4** (`lawLaxOrd`), with no premise.
* `alloc_sem`: `+need-ord-alloc-regs` changes `re-gen` only, the need has the shape it was given and new
  registers, none twice, and no pair of two `%none`s.  `laxIn_ord`, `fits_ord`: (LAXIN) and `fits` of a need
  are those of its shape.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. LawA L3: `+lay-of` -/

theorem tbind_zero {x : Option Tone} {k : Noun → Option Tone} {v : Noun} (h : tbind x k = some (Tone.zero v)) :
    ∃ a, x = some (Tone.zero a) ∧ k a = some (Tone.zero v) := by
  cases x with
  | none => simp [tbind] at h
  | some t =>
    cases t with
    | zero p => exact ⟨p, rfl, h⟩
    | one _ => simp [tbind] at h
    | two _ => simp [tbind] at h

theorem fitsLay_w (v : Noun) : fitsLay Lay.w v = true := by cases v <;> rfl

theorem fitsLay_p (v : Noun) : fitsLay Lay.p v = true := by cases v <;> rfl

theorem fitsLay_x (v : Noun) : fitsLay Lay.x v = false := by cases v <;> rfl

/-- The halves of a cell that fits a lay fit the halves of the lay. -/
theorem fitsLay_halves {a : Lay} {x y : Noun} (h : fitsLay a (Noun.cell x y) = true) :
    fitsLay (layHed a) x = true ∧ fitsLay (layTel a) y = true := by
  cases a with
  | w => exact ⟨fitsLay_w x, fitsLay_w y⟩
  | p => exact ⟨fitsLay_p x, fitsLay_p y⟩
  | x => rw [fitsLay_x] at h; cases h
  | cell hd tl => simpa [fitsLay, layHed, layTel] using h

/-- `+lay-slot`: the part of a noun at an axis fits the lay of the part. -/
theorem laySlot_fits : ∀ (axe : Nat), 1 ≤ axe → ∀ (a : Lay) (s v : Noun), fitsLay a s = true →
    slot? axe s = some v → fitsLay (laySlot a axe) v = true
  | axe, hax, a, s, v, hf, hs => by
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [slot?_one] at hs
      cases hs
      rw [laySlot.eq_def, dite_eq_left (Nat.le_refl 1)]; exact hf
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      rw [slot?_cap h2] at hs
      rw [laySlot.eq_def, dite_eq_right h1]
      cases s with
      | atom k => cases hs
      | cell x y =>
        simp only at hs
        cases a with
        | w => exact fitsLay_w v
        | p => exact fitsLay_p v
        | x => rw [fitsLay_x] at hf; cases hf
        | cell hd tl =>
          have hh := fitsLay_halves hf
          simp only [layHed, layTel] at hh
          by_cases hc : cap axe = 2
          · simp only [hc, ite_true] at hs
            show fitsLay (if cap axe = 2 then laySlot hd (mas axe) else laySlot tl (mas axe)) v = true
            rw [ite_eq_left hc]
            exact laySlot_fits (mas axe) hm hd x v hh.1 hs
          · simp only [hc, ite_false] at hs
            show fitsLay (if cap axe = 2 then laySlot hd (mas axe) else laySlot tl (mas axe)) v = true
            rw [ite_eq_right hc]
            exact laySlot_fits (mas axe) hm tl y v hh.2 hs
termination_by axe => axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+lay-join`: what fits the lay of a branch fits the lay of the fork. -/
theorem layJoin_fits : ∀ (a b : Lay) (v : Noun), fitsLay a v = true ∨ fitsLay b v = true →
    fitsLay (layJoin a b) v = true
  | Lay.x, b, v, h => by
    rw [fitsLay_x] at h
    have e : layJoin Lay.x b = b := by cases b <;> rfl
    rw [e]; exact h.elim (fun h => by cases h) id
  | Lay.w, Lay.x, v, _ => fitsLay_w v
  | Lay.p, Lay.x, v, _ => fitsLay_p v
  | Lay.cell ha ta, Lay.x, v, h => by
    rw [fitsLay_x] at h
    exact h.elim id (fun h => by cases h)
  | Lay.w, Lay.w, v, _ => fitsLay_w v
  | Lay.w, Lay.p, v, _ => fitsLay_p v
  | Lay.w, Lay.cell _ _, v, _ => fitsLay_p v
  | Lay.p, Lay.w, v, _ => fitsLay_p v
  | Lay.p, Lay.p, v, _ => fitsLay_p v
  | Lay.p, Lay.cell _ _, v, _ => fitsLay_p v
  | Lay.cell _ _, Lay.w, v, _ => fitsLay_p v
  | Lay.cell _ _, Lay.p, v, _ => fitsLay_p v
  | Lay.cell ha ta, Lay.cell hb tb, v, h => by
    cases v with
    | atom k => simp [fitsLay] at h
    | cell x y =>
      simp only [fitsLay, Bool.and_eq_true] at h
      show (fitsLay (layJoin ha hb) x && fitsLay (layJoin ta tb) y) = true
      rw [Bool.and_eq_true]
      rcases h with h | h
      · exact ⟨layJoin_fits ha hb x (Or.inl h.1), layJoin_fits ta tb y (Or.inl h.2)⟩
      · exact ⟨layJoin_fits ha hb x (Or.inr h.1), layJoin_fits ta tb y (Or.inr h.2)⟩

/-- `+lay-edit`: a noun with a part replaced fits the lay with the lay of the part replaced. -/
theorem layEdit_fits : ∀ (axe : Nat), 1 ≤ axe → ∀ (rec don lay : Lay) (t x r : Noun), fitsLay rec t = true →
    fitsLay don x = true → edit? axe x t = some r → layEdit rec axe don = some lay → fitsLay lay r = true
  | axe, hax, rec, don, lay, t, x, r, hr, hd, he, hl => by
    by_cases h1 : axe = 1
    · subst h1
      have e : edit? 1 x t = some x := rfl
      rw [e] at he; cases he
      rw [layEdit] at hl; simp only [ite_true] at hl
      cases hl; exact hd
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      rw [layEdit] at hl
      simp only [h1, ite_false] at hl
      by_cases hx : rec = Lay.x
      · subst hx; rw [fitsLay_x] at hr; cases hr
      · simp only [hx, ite_false] at hl
        have h0 : ¬ axe = 0 := by omega
        simp only [h0, dite_false] at hl
        rw [edit?_cap h2] at he
        cases t with
        | atom k => cases he
        | cell th tt =>
          simp only at he
          have hh := fitsLay_halves hr
          by_cases hc : cap axe = 2
          · simp only [hc, ite_true] at he hl
            cases e1 : edit? (mas axe) x th with
            | none => rw [e1] at he; cases he
            | some r1 =>
              rw [e1] at he
              cases e2 : layEdit (layHed rec) (mas axe) don with
              | none => rw [e2] at hl; cases hl
              | some l1 =>
                rw [e2] at hl
                simp only [Option.map_some, Option.some.injEq] at he hl
                subst he; subst hl
                show (fitsLay l1 r1 && fitsLay (layTel rec) tt) = true
                rw [layEdit_fits (mas axe) hm (layHed rec) don l1 th x r1 hh.1 hd e1 e2, hh.2]; rfl
          · simp only [hc, ite_false] at he hl
            cases e1 : edit? (mas axe) x tt with
            | none => rw [e1] at he; cases he
            | some r1 =>
              rw [e1] at he
              cases e2 : layEdit (layTel rec) (mas axe) don with
              | none => rw [e2] at hl; cases hl
              | some l1 =>
                rw [e2] at hl
                simp only [Option.map_some, Option.some.injEq] at he hl
                subst he; subst hl
                show (fitsLay (layHed rec) th && fitsLay l1 r1) = true
                rw [layEdit_fits (mas axe) hm (layTel rec) don l1 tt x r1 hh.2 hd e1 e2, hh.1]; rfl
termination_by axe => axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- **LawA L3, `+lay-of`**: the product of a formula fits the lay of the formula, for a subject that fits the lay
of the subject. -/
theorem law_layOf (code : Bell → Option Nomm) : lawLayOf (gul := gul) code := by
  intro nm sub lay s v fuel
  induction fuel generalizing nm sub lay s v with
  | zero => intro t _ _ h; cases h
  | succ n ih =>
    intro t hl hs h
    have h' : nommStep libT gul code (nommF libT gul code n) (minkF libT gul n) t s nm =
        some (Tone.zero v) := h
    cases nm with
    | cons a b =>
      simp only [layOf] at hl
      cases ea : layOf a sub with
      | none => rw [ea] at hl; cases hl
      | some la =>
        rw [ea] at hl
        cases eb : layOf b sub with
        | none => rw [eb] at hl; cases hl
        | some lb =>
          rw [eb] at hl
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hl
          subst hl
          simp only [nommStep] at h'
          obtain ⟨x, hx, h'⟩ := tbind_zero h'
          obtain ⟨y, hy, h'⟩ := tbind_zero h'
          cases h'
          show (fitsLay la x && fitsLay lb y) = true
          rw [ih a sub la s x t ea hs hx, ih b sub lb s y t eb hs hy]; rfl
    | n0 p =>
      simp only [layOf, Option.some.injEq] at hl
      simp only [nommStep] at h'
      cases es : slot? p s with
      | none => rw [es] at h'; cases h'
      | some q =>
        rw [es] at h'
        cases h'
        by_cases hp : p = 0
        · subst hp
          have : slot? 0 s = none := rfl
          rw [this] at es; cases es
        · rw [ite_eq_right hp] at hl
          subst hl
          exact laySlot_fits p (by omega) sub s v hs es
    | n1 k => simp only [layOf, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n2 a b info => simp only [layOf, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n3 a => simp only [layOf, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n4 a => simp only [layOf, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n5 a b => simp only [layOf, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n12 a b => simp only [layOf, Option.some.injEq] at hl; subst hl; exact fitsLay_w v
    | n6 a b c =>
      simp only [layOf] at hl
      cases eb : layOf b sub with
      | none => rw [eb] at hl; cases hl
      | some lb =>
        rw [eb] at hl
        cases ec : layOf c sub with
        | none => rw [ec] at hl; cases hl
        | some lc =>
          rw [ec] at hl
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hl
          subst hl
          simp only [nommStep] at h'
          obtain ⟨x, _, h'⟩ := tbind_zero h'
          cases x with
          | cell _ _ => cases h'
          | atom k =>
            match k, h' with
            | 0, h' => exact layJoin_fits lb lc v (Or.inl (ih b sub lb s v t eb hs h'))
            | 1, h' => exact layJoin_fits lb lc v (Or.inr (ih c sub lc s v t ec hs h'))
            | _ + 2, h' => cases h'
    | n7 a b =>
      simp only [layOf] at hl
      cases ea : layOf a sub with
      | none => rw [ea] at hl; cases hl
      | some la =>
        rw [ea] at hl
        simp only [Option.bind_some] at hl
        simp only [nommStep] at h'
        obtain ⟨x, hx, h'⟩ := tbind_zero h'
        exact ih b la lay x v t hl (ih a sub la s x t ea hs hx) h'
    | n10 ax a b =>
      simp only [layOf] at hl
      cases eb : layOf b sub with
      | none => rw [eb] at hl; cases hl
      | some lb =>
        rw [eb] at hl
        cases ea : layOf a sub with
        | none => rw [ea] at hl; cases hl
        | some la =>
          rw [ea] at hl
          simp only [Option.bind_some] at hl
          simp only [nommStep] at h'
          by_cases h0 : ax = 0
          · rw [ite_eq_left h0] at h'; cases h'
          · rw [ite_eq_right h0] at h'
            obtain ⟨x, hx, h'⟩ := tbind_zero h'
            obtain ⟨y, hy, h'⟩ := tbind_zero h'
            cases ee : edit? ax y x with
            | none => rw [ee] at h'; cases h'
            | some r =>
              rw [ee] at h'
              cases h'
              exact layEdit_fits ax (by omega) lb la lay x y v (ih b sub lb s x t eb hs hx)
                (ih a sub la s y t ea hs hy) ee hl
    | n11s tag a body =>
      simp only [layOf] at hl
      simp only [nommStep] at h'
      obtain ⟨x, hx, h'⟩ := tbind_zero h'
      cases h'
      exact ih a sub lay s v t hl hs hx
    | n11d tag a b body =>
      simp only [layOf] at hl
      simp only [nommStep] at h'
      obtain ⟨c, _, h'⟩ := tbind_zero h'
      obtain ⟨x, hx, h'⟩ := tbind_zero h'
      cases h'
      exact ih b sub lay s v _ hl hs hx
    | mean a bl b body k =>
      simp only [layOf] at hl
      simp only [nommStep] at h'
      obtain ⟨c, _, h'⟩ := tbind_zero h'
      obtain ⟨x, hx, h'⟩ := tbind_zero h'
      cases h'
      exact ih b sub lay s v _ hl hs hx

/-! ## 2. LawA L4: `+lax-ord` -/

/-- (LAXIN) of a shape: inside a `%lax` part there is no pair and no `%both` (`laxIn` of `Run.lean`). -/
def laxInO : Bool → NeedOrd → Bool
  | _, NeedOrd.none => true
  | _, NeedOrd.this => true
  | i, NeedOrd.pair p q => !i && laxInO false p && laxInO false q
  | i, NeedOrd.both h t => !i && laxInO false h && laxInO false t
  | _, NeedOrd.lax h t => laxInO true h && laxInO true t

theorem NeedOrd.size_pos (s : NeedOrd) : 1 ≤ s.size := by
  cases s <;> simp only [NeedOrd.size] <;> omega

/-- **The cases of `+lax-ord`**: the shape it was given where that is `%none`; `%this`; a pair of what it gives
the halves, where both branches make the noun of parts; a `%lax` of what it gives the halves, where the branches
do not both make it of parts. -/
theorem laxOrd_cases (s : NeedOrd) (a b : Lay) :
    (laxOrd s a b = NeedOrd.none) ∨ (laxOrd s a b = NeedOrd.this) ∨
    (∃ ha ta hb tb, (if a = Lay.x then b else a) = Lay.cell ha ta ∧
      (if b = Lay.x then Lay.cell ha ta else b) = Lay.cell hb tb ∧
      (laxSh s).size < s.size ∧ (laxSt s).size < s.size ∧
      laxOrd s a b = NeedOrd.pair (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb)) ∨
    (∃ a' b', (if a = Lay.x then b else a) = a' ∧ (if b = Lay.x then a' else b) = b' ∧ a' ≠ Lay.x ∧
      (∀ ha ta hb tb, ¬ (a' = Lay.cell ha ta ∧ b' = Lay.cell hb tb)) ∧
      (laxSh s).size < s.size ∧ (laxSt s).size < s.size ∧
      laxOrd s a b =
        NeedOrd.lax (laxOrd (laxSh s) (layHed a') (layHed b')) (laxOrd (laxSt s) (layTel a') (layTel b'))) := by
  by_cases hn : s = NeedOrd.none
  · left; rw [laxOrd]; simp only [dite_eq_left hn]; exact hn
  by_cases ht : s = NeedOrd.this
  · right; left
    rw [laxOrd]; simp only [dite_eq_right hn, dite_eq_left ht, ite_self]
  have z1 := laxSh_size s hn ht
  have z2 := laxSt_size s hn ht
  obtain ⟨L, hL⟩ : ∃ L, L = laxOrd s a b := ⟨_, rfl⟩
  rw [← hL]
  rw [laxOrd] at hL
  simp only [dite_eq_right hn, dite_eq_right ht] at hL
  generalize ha' : (if a = Lay.x then b else a) = a' at hL
  generalize hb' : (if b = Lay.x then a' else b) = b' at hL
  by_cases h1 : a' = Lay.x
  · rw [ite_eq_left h1] at hL; exact Or.inr (Or.inl hL)
  rw [ite_eq_right h1] at hL
  by_cases h2 : a' = Lay.w ∧ b' = Lay.w
  · rw [ite_eq_left h2] at hL; exact Or.inr (Or.inl hL)
  rw [ite_eq_right h2] at hL
  cases a' with
  | cell ha ta =>
    cases b' with
    | cell hb tb =>
      have hL' : L = if Compiler.consOrd (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb) = NeedOrd.none
          then NeedOrd.this else Compiler.consOrd (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb) := hL
      by_cases hc : Compiler.consOrd (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb) = NeedOrd.none
      · rw [ite_eq_left hc] at hL'; exact Or.inr (Or.inl hL')
      · rw [ite_eq_right hc] at hL'
        have e : Compiler.consOrd (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb) =
            NeedOrd.pair (laxOrd (laxSh s) ha hb) (laxOrd (laxSt s) ta tb) := by
          unfold Compiler.consOrd at hc ⊢
          by_cases hh : laxOrd (laxSh s) ha hb = NeedOrd.none ∧ laxOrd (laxSt s) ta tb = NeedOrd.none
          · rw [ite_eq_left hh] at hc; exact absurd rfl hc
          · rw [ite_eq_right hh]
        exact Or.inr (Or.inr (Or.inl ⟨ha, ta, hb, tb, rfl, hb', z1, z2, hL'.trans e⟩))
    | w =>
      by_cases hw : laxWhole s = true
      · exact Or.inr (Or.inl (hL.trans (ite_eq_left hw)))
      · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, hb', h1, (fun _ _ _ _ h => by cases h.2), z1, z2,
          hL.trans (ite_eq_right hw)⟩))
    | p =>
      by_cases hw : laxWhole s = true
      · exact Or.inr (Or.inl (hL.trans (ite_eq_left hw)))
      · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, hb', h1, (fun _ _ _ _ h => by cases h.2), z1, z2,
          hL.trans (ite_eq_right hw)⟩))
    | x =>
      by_cases hw : laxWhole s = true
      · exact Or.inr (Or.inl (hL.trans (ite_eq_left hw)))
      · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, hb', h1, (fun _ _ _ _ h => by cases h.2), z1, z2,
          hL.trans (ite_eq_right hw)⟩))
  | w =>
    by_cases hw : laxWhole s = true
    · exact Or.inr (Or.inl (hL.trans (ite_eq_left hw)))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, hb', h1, (fun _ _ _ _ h => by cases h.1), z1, z2,
        hL.trans (ite_eq_right hw)⟩))
  | p =>
    by_cases hw : laxWhole s = true
    · exact Or.inr (Or.inl (hL.trans (ite_eq_left hw)))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, hb', h1, (fun _ _ _ _ h => by cases h.1), z1, z2,
        hL.trans (ite_eq_right hw)⟩))
  | x => exact absurd rfl h1

/-- A lay that holds the noun whole or as the subject does. -/
def LayFlat (a : Lay) : Prop := a = Lay.w ∨ a = Lay.p

theorem LayFlat.hed {a : Lay} (h : LayFlat a) : LayFlat (layHed a) := by
  rcases h with rfl | rfl <;> simp [layHed, LayFlat]

theorem LayFlat.tel {a : Lay} (h : LayFlat a) : LayFlat (layTel a) := by
  rcases h with rfl | rfl <;> simp [layTel, LayFlat]

/-- **`+lax-ord`**, by induction on the size of the shape: no pair inside a `%lax` part; none at all where one
branch holds the noun whole or as its subject does; and a noun that fits the lay of either branch has the parts
that the shape names. -/
theorem laxOrd_all : ∀ (n : Nat) (s : NeedOrd) (a b : Lay), s.size ≤ n →
    laxInO false (laxOrd s a b) = true ∧
    ((LayFlat a ∨ LayFlat b) → laxInO true (laxOrd s a b) = true) ∧
    ∀ v, fitsLay a v = true ∨ fitsLay b v = true → hasPartsOrd (laxOrd s a b) v = true
  | 0, s, _, _, h => by have := NeedOrd.size_pos s; omega
  | n + 1, s, a, b, hsz => by
    rcases laxOrd_cases s a b with e | e | ⟨ha, ta, hb, tb, ea, eb, z1, z2, e⟩ | ⟨a', b', ea, eb, hax, hnc, z1, z2, e⟩
    · rw [e]; exact ⟨rfl, fun _ => rfl, fun v _ => by cases v <;> rfl⟩
    · rw [e]; exact ⟨rfl, fun _ => rfl, fun v _ => by cases v <;> rfl⟩
    · obtain ⟨i1, _, p1⟩ := laxOrd_all n (laxSh s) ha hb (by omega)
      obtain ⟨i2, _, p2⟩ := laxOrd_all n (laxSt s) ta tb (by omega)
      rw [e]
      refine ⟨by simp [laxInO, i1, i2], fun hf => ?_, fun v hv => ?_⟩
      · exfalso
        rcases hf with hf | hf
        · have hax' : a ≠ Lay.x := by rcases hf with rfl | rfl <;> simp
          rw [ite_eq_right hax'] at ea
          rcases hf with rfl | rfl <;> cases ea
        · have hbx : b ≠ Lay.x := by rcases hf with rfl | rfl <;> simp
          rw [ite_eq_right hbx] at eb
          rcases hf with rfl | rfl <;> cases eb
      · rcases hv with hv | hv
        · have hax' : a ≠ Lay.x := fun h => by rw [h, fitsLay_x] at hv; cases hv
          rw [ite_eq_right hax'] at ea
          rw [ea] at hv
          cases v with
          | atom k => simp [fitsLay] at hv
          | cell x y =>
            simp only [fitsLay, Bool.and_eq_true] at hv
            show (hasPartsOrd _ x && hasPartsOrd _ y) = true
            rw [p1 x (Or.inl hv.1), p2 y (Or.inl hv.2)]; rfl
        · have hbx : b ≠ Lay.x := fun h => by rw [h, fitsLay_x] at hv; cases hv
          rw [ite_eq_right hbx] at eb
          rw [eb] at hv
          cases v with
          | atom k => simp [fitsLay] at hv
          | cell x y =>
            simp only [fitsLay, Bool.and_eq_true] at hv
            show (hasPartsOrd _ x && hasPartsOrd _ y) = true
            rw [p1 x (Or.inr hv.1), p2 y (Or.inr hv.2)]; rfl
    · obtain ⟨_, f1, _⟩ := laxOrd_all n (laxSh s) (layHed a') (layHed b') (by omega)
      obtain ⟨_, f2, _⟩ := laxOrd_all n (laxSt s) (layTel a') (layTel b') (by omega)
      have hbx : b' ≠ Lay.x := by
        intro h
        by_cases hb0 : b = Lay.x
        · rw [ite_eq_left hb0] at eb; exact hax (eb.trans h)
        · rw [ite_eq_right hb0] at eb; exact hb0 (eb.trans h)
      have hflat : LayFlat a' ∨ LayFlat b' := by
        cases a' with
        | w => exact Or.inl (Or.inl rfl)
        | p => exact Or.inl (Or.inr rfl)
        | x => exact absurd rfl hax
        | cell ha ta =>
          cases b' with
          | w => exact Or.inr (Or.inl rfl)
          | p => exact Or.inr (Or.inr rfl)
          | x => exact absurd rfl hbx
          | cell hb tb => exact absurd ⟨rfl, rfl⟩ (hnc ha ta hb tb)
      have hin : laxInO true (laxOrd s a b) = true := by
        rw [e]
        show (laxInO true _ && laxInO true _) = true
        rw [f1 (hflat.elim (fun h => Or.inl h.hed) (fun h => Or.inr h.hed)),
          f2 (hflat.elim (fun h => Or.inl h.tel) (fun h => Or.inr h.tel))]; rfl
      refine ⟨?_, fun _ => hin, fun v _ => by rw [e]; cases v <;> rfl⟩
      rw [e] at hin ⊢
      exact hin

/-- **LawA L4, `+lax-ord`**: a noun that fits the lay of either branch has every part that the need names. -/
theorem law_laxOrd : lawLaxOrd := fun s a b v h => (laxOrd_all _ s a b (Nat.le_refl _)).2.2 v h

/-- The shape that `+lax-ord` gives has no pair inside a `%lax` part. -/
theorem laxOrd_laxIn (s : NeedOrd) (a b : Lay) : laxInO false (laxOrd s a b) = true :=
  (laxOrd_all _ s a b (Nat.le_refl _)).1

/-! ## 3. `+need-ord-alloc-regs` -/

theorem re_only_trans {g g1 g2 : Gen TM} (h1 : g1 = { g with re := g1.re }) (h2 : g2 = { g1 with re := g2.re }) :
    g2 = { g with re := g2.re } := by
  have e : ({ g1 with re := g2.re } : Gen TM) = { g with re := g2.re } := by rw [h1]
  exact h2.trans e

/-- **`+need-ord-alloc-regs`**: only `re-gen` grows; the need has the shape, its registers are new, none twice,
and it holds no pair of two `%none`s. -/
theorem alloc_sem : ∀ (lo : NeedOrd) (g g' : Gen TM) (l : Need), needOrdAllocRegs lo g = some (l, g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (flattenNeed l).Nodup ∧
    (∀ x ∈ flattenNeed l, g.re ≤ x ∧ x < g'.re) ∧ needToOrd l = lo ∧ NoPNN l
  | NeedOrd.none, g, g', l, h => by
    have h' : some (Need.none, g) = some (l, g') := h
    cases h'
    exact ⟨rfl, Nat.le_refl _, List.nodup_nil, fun x hx => by simp [flattenNeed] at hx, rfl, trivial⟩
  | NeedOrd.this, g, g', l, h => by
    have h' : some (Need.this g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (l, g') := h
    cases h'
    exact ⟨rfl, Nat.le_succ _, by simp [flattenNeed], fun x hx => by
      simp only [flattenNeed, List.mem_singleton] at hx
      subst hx; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩, rfl, trivial⟩
  | NeedOrd.pair p q, g, g', l, h => by
    rw [needOrdAllocRegs] at h
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    obtain ⟨r1, le1, nd1, rg1, o1, n1⟩ := alloc_sem p g g1 hh e1
    obtain ⟨r2, le2, nd2, rg2, o2, n2⟩ := alloc_sem q g1 g2 tt e2
    by_cases hc : hh = Need.none ∧ tt = Need.none
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      refine ⟨re_only_trans r1 r2, Nat.le_trans le1 le2, ?_, ?_, by simp [needToOrd, o1, o2], ⟨hc, n1, n2⟩⟩
      · show (flattenNeed hh ++ flattenNeed tt).Nodup
        rw [List.nodup_append]
        exact ⟨nd1, nd2, fun x hx y hy e => by have := (rg1 x hx).2; have := (rg2 y hy).1; omega⟩
      · intro x hx
        simp only [flattenNeed, List.mem_append] at hx
        rcases hx with hx | hx
        · have := rg1 x hx; omega
        · have := rg2 x hx; omega
  | NeedOrd.both p q, g, g', l, h => by
    rw [needOrdAllocRegs] at h
    obtain ⟨r, g0, e0, h⟩ := bindC_some h
    have e0' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (r, g0) := e0
    cases e0'
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    obtain ⟨r1, le1, nd1, rg1, o1, n1⟩ := alloc_sem p _ g1 hh e1
    obtain ⟨r2, le2, nd2, rg2, o2, n2⟩ := alloc_sem q g1 g2 tt e2
    have le1' : g.re + 1 ≤ g1.re := le1
    by_cases hc : hh = Need.none ∧ tt = Need.none
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      refine ⟨re_only_trans (re_only_trans rfl r1) r2, by omega, ?_, ?_, by simp [needToOrd, o1, o2], ⟨n1, n2⟩⟩
      · show (g.re :: (flattenNeed hh ++ flattenNeed tt)).Nodup
        rw [List.nodup_cons, List.nodup_append]
        refine ⟨fun hin => ?_, nd1, nd2, fun x hx y hy e => by have := (rg1 x hx).2; have := (rg2 y hy).1; omega⟩
        rcases List.mem_append.1 hin with hx | hx
        · have := (rg1 _ hx).1; have : g.re + 1 ≤ g.re := this; omega
        · have := (rg2 _ hx).1; omega
      · intro x hx
        simp only [flattenNeed, List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx | hx
        · omega
        · have := rg1 x hx; have : g.re + 1 ≤ x := this.1; omega
        · have := rg2 x hx; omega
  | NeedOrd.lax p q, g, g', l, h => by
    rw [needOrdAllocRegs] at h
    obtain ⟨g0r, g0, e0, h⟩ := bindC_some h
    have e0' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (g0r, g0) := e0
    cases e0'
    obtain ⟨r, g0', e0, h⟩ := bindC_some h
    have e0' : some (g.re + 1, ({ g with re := g.re + 1 + 1 } : Gen TM)) = some (r, g0') := e0
    cases e0'
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    obtain ⟨r1, le1, nd1, rg1, o1, n1⟩ := alloc_sem p _ g1 hh e1
    obtain ⟨r2, le2, nd2, rg2, o2, n2⟩ := alloc_sem q g1 g2 tt e2
    have le1' : g.re + 1 + 1 ≤ g1.re := le1
    obtain ⟨rfl, rfl⟩ := pureC_some h
    refine ⟨re_only_trans (re_only_trans rfl r1) r2, by omega, ?_, ?_, by simp [needToOrd, o1, o2], ⟨n1, n2⟩⟩
    · show (g.re :: (g.re + 1) :: (flattenNeed hh ++ flattenNeed tt)).Nodup
      rw [List.nodup_cons, List.nodup_cons, List.nodup_append]
      refine ⟨fun hin => ?_, fun hin => ?_, nd1, nd2,
        fun x hx y hy e => by have := (rg1 x hx).2; have := (rg2 y hy).1; omega⟩
      · rcases List.mem_cons.1 hin with hx | hx
        · omega
        · rcases List.mem_append.1 hx with hx | hx
          · have := (rg1 _ hx).1; have : g.re + 1 + 1 ≤ g.re := this; omega
          · have := (rg2 _ hx).1; omega
      · rcases List.mem_append.1 hin with hx | hx
        · have := (rg1 _ hx).1; have : g.re + 1 + 1 ≤ g.re + 1 := this; omega
        · have := (rg2 _ hx).1; omega
    · intro x hx
      simp only [flattenNeed, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | rfl | hx | hx
      · omega
      · omega
      · have := rg1 x hx; have : g.re + 1 + 1 ≤ x := this.1; omega
      · have := rg2 x hx; omega

/-- `+need-ord-alloc-regs` makes no `%both` of two `%none`s: it crashes on one, as on a
`%pair` of two. -/
theorem alloc_noBNN : ∀ (lo : NeedOrd) (g g' : Gen TM) (l : Need), needOrdAllocRegs lo g = some (l, g') → NoBNN l
  | NeedOrd.none, g, g', l, h => by
    have h' : some (Need.none, g) = some (l, g') := h
    cases h'; trivial
  | NeedOrd.this, g, g', l, h => by
    have h' : some (Need.this g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (l, g') := h
    cases h'; trivial
  | NeedOrd.pair p q, g, g', l, h => by
    rw [needOrdAllocRegs] at h
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    by_cases hc : hh = Need.none ∧ tt = Need.none
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact ⟨alloc_noBNN p g g1 hh e1, alloc_noBNN q g1 g2 tt e2⟩
  | NeedOrd.both p q, g, g', l, h => by
    rw [needOrdAllocRegs] at h
    obtain ⟨r, g0, e0, h⟩ := bindC_some h
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    by_cases hc : hh = Need.none ∧ tt = Need.none
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h
      obtain ⟨rfl, rfl⟩ := pureC_some h
      exact ⟨hc, alloc_noBNN p g0 g1 hh e1, alloc_noBNN q g1 g2 tt e2⟩
  | NeedOrd.lax p q, g, g', l, h => by
    rw [needOrdAllocRegs] at h
    obtain ⟨r0, g0, e0, h⟩ := bindC_some h
    obtain ⟨r, g0', e0', h⟩ := bindC_some h
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨tt, g2, e2, h⟩ := bindC_some h
    obtain ⟨rfl, rfl⟩ := pureC_some h
    exact ⟨alloc_noBNN p g0' g1 hh e1, alloc_noBNN q g1 g2 tt e2⟩

/-- (LAXIN) of a need is that of its shape. -/
theorem laxIn_ord : ∀ (i : Bool) (l : Need), laxIn i l = laxInO i (needToOrd l)
  | _, Need.none => rfl
  | _, Need.this _ => rfl
  | i, Need.pair p q => by simp only [laxIn, laxInO, needToOrd, laxIn_ord false p, laxIn_ord false q]
  | i, Need.both _ h t => by simp only [laxIn, laxInO, needToOrd, laxIn_ord false h, laxIn_ord false t]
  | _, Need.lax _ _ h t => by simp only [laxIn, laxInO, needToOrd, laxIn_ord true h, laxIn_ord true t]

/-- A noun fits a need exactly when it has the parts that the shape of the need names. -/
theorem fits_ord : ∀ (l : Need) (v : Noun), fits l v = hasPartsOrd (needToOrd l) v
  | Need.none, v => by cases v <;> rfl
  | Need.this _, v => by cases v <;> rfl
  | Need.pair p q, Noun.cell a b => by simp only [fits, hasPartsOrd, needToOrd, fits_ord p a, fits_ord q b]
  | Need.pair _ _, Noun.atom _ => rfl
  | Need.both _ h t, Noun.cell a b => by simp only [fits, hasPartsOrd, needToOrd, fits_ord h a, fits_ord t b]
  | Need.both _ _ _, Noun.atom _ => rfl
  | Need.lax _ _ _ _, v => by cases v <;> rfl

end Formalization.SkaModel.RunSpec
