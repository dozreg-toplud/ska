import lemmas.RunS.RunMeanDefer

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The trap of a `%mean` node fits its bell (track FIN, run eighteen, 2026-12-22)

`Annot.mean` says since run eighteen that every product of the trap formula on the subjects of the node fits the
sock of the bell of the node and is a cell whose head is the formula of the bell (the bell is that of the call
`[%2 [%0 1] %0 2]` on the product of the trap formula, Hoon lines 2700 to 2710).  Here:

* `capeNorm`, `Drv.sockNorm`: (CAPE-NORM), no `[| |]` in a cape (moved here from `lemmas/Fin/FinGate.lean` and
  `FinEnvSure.lean` with `Drv.fits_hed`, `Drv.fits_tel`, `Drv.sureAt_none_cell`, same names);
* `annot_mean_trap`: the two premises read back off an `Annot` of a `%mean` nomm;
* `trap_of_fits`: on a subject that fits the `%mean` NODE, a product of the trap nomm fits the sock of the bell
  and is a cell with the formula of the bell as its head;
* `trap_cell`: (TRAP-CELL), which the law of the deferred `%mean` with a soft call takes (`defer_soft`,
  `RunMeanSoft.lean`): where `+cell-sure` says that the sock of the bell knows a cell, the trap is no atom.

(TRAP-CELL) was a premise `TrapCell code p b` of `ClsG.meanSoft` until run eighteen.  That form could not hold: it
asked every subject that fits the trap nomm `p` ALONE, and `[[%1 k] %0 1]` fits every noun while the bell is
tied to the trap only through the node (a Lean witness was in `lemmas/Fin/FinTrapCell.lean` of commit
`dc7006fa`).  It is a theorem at the subjects that fit the node; `ClsG.meanSoft` keeps the static fact
`Drv.sockNorm b.less = true`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {gul : Noun}

/-- **A normalized cape**: no cell of two capes that know nothing (`[| |]` is `|`). -/
def capeNorm : Cape → Bool
  | Cape.cell h t => !(h.isNo && t.isNo) && capeNorm h && capeNorm t
  | _ => true

namespace Drv

/-- (CAPE-NORM) of a sock: its cape holds no `[| |]`. -/
def sockNorm : Sock → Bool
  | Sock.void => true
  | Sock.mk c _ => capeNorm c

theorem fits_hed {k : Sock} {xa xb : Noun} (hn : sockNorm k = true) (hf : SkaModel.Fits k (C xa xb)) :
    sockNorm (So.hed k) = true ∧ SkaModel.Fits (So.hed k) xa := by
  rcases k with _ | ⟨c, d⟩
  · exact hf.elim
  · rcases c with _ | _ | ⟨ch, ct⟩ <;> rcases d with _ | ⟨dh, dt⟩ <;>
      simp_all [So.hed, Sock.dunno, sockNorm, capeNorm, SkaModel.Fits, FitsCape]
    all_goals
      rcases hf with ⟨h1, h2⟩ | ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, f1, f2⟩
      · rcases hn.1.1 with h | h <;> simp_all
      · assumption

theorem fits_tel {k : Sock} {xa xb : Noun} (hn : sockNorm k = true) (hf : SkaModel.Fits k (C xa xb)) :
    sockNorm (So.tel k) = true ∧ SkaModel.Fits (So.tel k) xb := by
  rcases k with _ | ⟨c, d⟩
  · exact hf.elim
  · rcases c with _ | _ | ⟨ch, ct⟩ <;> rcases d with _ | ⟨dh, dt⟩ <;>
      simp_all [So.tel, Sock.dunno, sockNorm, capeNorm, SkaModel.Fits, FitsCape]
    all_goals
      rcases hf with ⟨h1, h2⟩ | ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, f1, f2⟩
      · rcases hn.1.1 with h | h <;> simp_all
      · assumption

private theorem sureAt_one0 (sur : NeedOrd) (k : Sock) : sureAt 1 sur k = cellSure sur k := by
  rw [sureAt]; simp

private theorem sureAt_step0 {a : Nat} (ha : 2 ≤ a) (sur : NeedOrd) (k : Sock) :
    sureAt a sur k = if cap a = 2 then sureAt (mas a) (ordHed sur) (So.hed k)
      else sureAt (mas a) (ordTel sur) (So.tel k) := by
  rw [sureAt]; simp [show a ≠ 1 by omega, show a ≠ 0 by omega]

/-- At a normal sock, `+sure-at` of `[%none ~]` is `&` only where every subject that fits is a cell. -/
theorem sureAt_none_cell : ∀ (z : Nat) (k : Sock) (x : Noun) (a : Nat), sockNorm k = true → SkaModel.Fits k x →
    sureAt z NeedOrd.none k = some true → slot? z x = some (Noun.atom a) → False := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro k x a hn hf h hs
    by_cases h1 : z = 1
    · subst h1
      rw [sureAt_one0] at h
      rw [show slot? 1 x = some x by simp [slot?, axisPath, axisPathFuel, slotAtPath]] at hs
      cases hs
      rcases k with _ | ⟨c, d⟩
      · exact hf.elim
      · rcases c with _ | _ | ⟨ch, ct⟩ <;> rcases d with _ | ⟨dh, dt⟩ <;>
          simp_all [cellSure, sockNorm, capeNorm, SkaModel.Fits, FitsCape]
    · by_cases h0 : z = 0
      · subst h0
        rw [sureAt] at h
        simp at h
      · have hz : 2 ≤ z := by omega
        rw [sureAt_step0 hz] at h
        rw [slot?_cap hz] at hs
        cases x with
        | atom _ => cases hs
        | cell xa xb =>
          have hs' : slot? (mas z) (if cap z = 2 then xa else xb) = some (Noun.atom a) := hs
          by_cases hc : cap z = 2
          · rw [if_pos hc] at h hs'
            exact ih (mas z) (mas_lt z hz) _ xa a (fits_hed hn hf).1 (fits_hed hn hf).2 h hs'
          · rw [if_neg hc] at h hs'
            exact ih (mas z) (mas_lt z hz) _ xb a (fits_tel hn hf).1 (fits_tel hn hf).2 h hs'

end Drv

/-- **The two premises of `Annot.mean`, read back**: an `Annot` of a `%mean` nomm gives the formula `h` of the
trap with its annotation, and on the subjects of `P` every product of `h` fits the sock of the bell and is a cell
whose head is the formula of the bell. -/
theorem annot_mean_trap {lib : Lib} {code : Bell → Option Nomm} :
    ∀ {P : Noun → Prop} {f : Noun} {n : Nomm}, Annot lib code P f n →
      ∀ {p q : Nomm} {b : Bell} {body : Noun} {k : Option Noun}, n = Nomm.mean p b q body k →
      ∃ h, Annot lib code P h p ∧
        (∀ x gul y, P x → Mink lib gul [] x h (Tone.zero y) → SkaModel.Fits b.less y) ∧
        (∀ x gul y, P x → Mink lib gul [] x h (Tone.zero y) → ∃ t, y = C b.fol t) := by
  intro P f n hA
  induction hA with
  | mean h1 _ _ hl hc _hfc _ _ => intro p q b body k e; cases e; exact ⟨_, h1, hl, hc⟩
  | memo _ _ _hfs ih => intro p q b body k e; exact ih e
  | six0 _ _ _hfs ih => intro p q b body k e; exact ih e
  | six1 _ _ _hfs ih => intro p q b body k e; exact ih e
  | _ => intro p q b body k e; cases e

/-- **The trap of a `%mean` node fits its bell**: on a subject that fits the node, a product of the trap nomm
fits the sock of the bell of the node and is a cell whose head is the formula of the bell.  At every gate and
every trace. -/
theorem trap_of_fits {code : Bell → Option Nomm} (hc : CodeOK libT code) {p q : Nomm} {b : Bell} {body : Noun}
    {k : Option Noun} {x : Noun} (hf : Fits (gul := gul) code (Nomm.mean p b q body k) x) {gul : Noun} {m : Nat} {t : Trace}
    {trap : Noun} (hm : nommF libT gul code m t x p = some (Tone.zero trap)) :
    SkaModel.Fits b.less trap ∧ ∃ tl, trap = C b.fol tl := by
  obtain ⟨⟨P, f, hA, hP⟩, -⟩ := hf
  obtain ⟨h, hp, hl, hcl⟩ := annot_mean_trap hA rfl
  obtain ⟨n, hn⟩ := (nomm_agree libT gul code hc hp hP t _).mpr ⟨m, hm⟩
  have hk : Mink libT gul [] x h (Tone.zero trap) := ⟨n, mink_nil_of_zero hn⟩
  exact ⟨hl x gul trap hP hk, hcl x gul trap hP hk⟩

/-- **(TRAP-CELL)**: on a subject that fits a `%mean` node whose bell has a normal sock, the product of the trap
nomm is no atom at an axis where `+cell-sure` (Hoon line 7963) says the sock of the bell knows a cell.  The bond
of the soft call of kind `%mean` cuts the trap by the need of the arm with `sure` `[%none ~]` (`softCut`); at an
atom where the sock knows a cell the model has no branch.  (The fit is asked of the NODE: the bell is tied to
the trap only through it, and the trap nomm alone fits subjects on which the fact is false.) -/
theorem trap_cell {code : Bell → Option Nomm} (hc : CodeOK libT code) {p q : Nomm} {b : Bell} {body : Noun}
    {k : Option Noun} (hn : Drv.sockNorm b.less = true) {x : Noun} (hf : Fits (gul := gul) code (Nomm.mean p b q body k) x)
    {m : Nat} {t : Trace} {trap : Noun} (hm : nommF libT gul code m t x p = some (Tone.zero trap))
    {z a : Nat} (hz : sureAt z NeedOrd.none b.less = some true) (hs : slot? z trap = some (Noun.atom a)) :
    False :=
  Drv.sureAt_none_cell z b.less trap a hn (trap_of_fits hc hf hm).1 hz hs

end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec
#print axioms annot_mean_trap
#print axioms trap_of_fits
#print axioms trap_cell
end Axioms
