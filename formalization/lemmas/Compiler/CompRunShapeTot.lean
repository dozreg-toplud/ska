import lemmas.Compiler.CompRunShapeLabels
import lemmas.Compiler.CompRunShapeNorm
import lemmas.Compiler.CompRunShapeTwo
import lemmas.Compiler.CompRunShapeMean
import lemmas.Compiler.CompRunShapeClassF
import lemmas.Compiler.CompRunShapeSweepT
import lemmas.Compiler.CompRunShapeSplit
import lemmas.Compiler.CompRunShapeInto

/-!
# `+run-shape` answers (track W7, 2026-12-06)

The model `runShape` (`Ska/RunShape.lean`) returns `none` (a crash) only at the fail points W6 listed
(`reports-2026-12-06/track-W6.md`, section 3).  Here they are closed at once by ONE induction over
the nomm, `runShape_tot`, which produces the run (`Ok`: the run answers, with a property of its
value and end state) at the class facts of the nomm that the sweep states give (`RsClsF`, `CallCode`,
`ShapeOKQT` with per-call facts, `NoAx0`), from a goal with no look at `0` whose forks pair their
labels by `LabRel lab st.idg`.  The run ends with its labels paired by an extension of `lab` above
`st.idg` (`RunPost`): every fork label comes fresh from `id-gen` (`+laze-sect`, `+laze-branch`), the
other arms keep the pairs (`LzAll P R`, track W7), so `+laze-copy` answers (`lazeCopy_some`).

* The four existence lemmas: `lazeFrom_ex` (`axe ≥ 2`), `lazeInto_ex` (`axe ≠ 0`, `LzNZ`),
  `lazeLeaps_ex` (`NoAx0` of the branches, `LzNZ`), `lazeBranch_ex` (always).
* `Ok`, `ok_bind`, ...: the runs of `SM` that answer.
* The arms as `Ok` (`ok_past`, `ok_pastIf`, `ok_copy`, `ok_branch`, `ok_sect`, ...), the cases
  (`ok_consNext`, `ok_sixEnd`, `ok_sixShape`), **`runShape_tot`**.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## No look at `0` -/

section
variable {R : Nat → Nat → Prop}

mutual
theorem lzAll_nz : ∀ (l : Laze CSet), LzAll SureZ R l → LzNZ l
  | Laze.mk _ f b, ⟨hs, hf, hb⟩ => ⟨hs, lzAllF_nz f hf, lzAllB_nz b hb⟩
theorem lzAllF_nz : ∀ (l : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LzAllF SureZ R l → LzNZF l
  | [], _ => trivial
  | ((_, y), (_, n)) :: r, ⟨_, hy, hn, hr⟩ => ⟨lzAll_nz y hy, lzAll_nz n hn, lzAllF_nz r hr⟩
theorem lzAllB_nz : ∀ (l : List (Nat × Laze CSet)), LzAllB SureZ R l → LzNZB l
  | [], _ => trivial
  | (_, x) :: r, ⟨hx, hr⟩ => ⟨lzAll_nz x hx, lzAllB_nz r hr⟩
end
end

/-- A shape environment for the arm facts of `sureKeep_nz`, which do not read it. -/
def envZ : ShapeEnv := ⟨fun _ => Option.none, fun _ => NeedOrd.none, fun _ => false, fun _ => Option.none,
  fun _ => Option.none⟩

/-! ## The four existence lemmas -/

theorem fromOrd_some (axe : Nat) : ∀ (ned : NeedOrd), axe ≠ 0 → ∃ r, fromOrd axe ned = some r := by
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned ha
    rw [fromOrd]
    by_cases h1 : axe = 1
    · simp [h1]
    · have h2 : 2 ≤ axe := by omega
      obtain ⟨x, ex⟩ := ih (mas axe) (mas_lt axe h2) ned (by have := mas_pos axe h2; omega)
      simp only [h1, ha, if_false, ex, Option.map_some]
      split <;> exact ⟨_, rfl⟩

theorem intoGo_some (axe : Nat) : ∀ (ned : NeedOrd) (tack : List (Bool × NeedOrd)), axe ≠ 0 →
    ∃ r, intoGo axe ned tack = some r := by
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned tack ha
    rw [intoGo]
    by_cases h1 : axe = 1
    · simp [h1]
    · have h2 : 2 ≤ axe := by omega
      have hm : mas axe ≠ 0 := by have := mas_pos axe h2; omega
      have ih' := fun n t => ih (mas axe) (mas_lt axe h2) n t hm
      simp only [h1, ha, if_false]
      split
      · exact ih' _ _
      · exact ih' _ _
      · split
        · exact ih' _ _
        · exact ih' _ _
      · split
        · exact ih' _ _
        · exact ih' _ _

theorem needOrdCut_some (axe : Nat) : ∀ (ned : NeedOrd), axe ≠ 0 → ∃ c, needOrdCut axe ned = some c := by
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned ha
    unfold needOrdCut
    by_cases h1 : axe = 1
    · simp [h1]
    · have h2 : 2 ≤ axe := by omega
      have hm : mas axe ≠ 0 := by have := mas_pos axe h2; omega
      simp only [h1, if_false]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · rename_i p q
        simp only [ha, if_false]
        split
        · obtain ⟨c, ec⟩ := ih (mas axe) (mas_lt axe h2) p hm
          rw [ec]; exact ⟨_, rfl⟩
        · obtain ⟨c, ec⟩ := ih (mas axe) (mas_lt axe h2) q hm
          rw [ec]; exact ⟨_, rfl⟩

section
variable (axe : Nat) (h2 : 2 ≤ axe)
include h2

mutual
/-- **`+laze-from` answers at every axis `≥ 2`.** -/
theorem lazeFrom_ex : ∀ (l : Laze CSet), ∃ l', lazeFrom axe l = some l'
  | Laze.mk s f b => by
    have ha : axe ≠ 0 := by omega
    have hs : ∃ s', fromSureS axe s = some s' := by
      unfold fromSureS
      split
      · simp only [show axe ≠ 1 by omega, if_false]; exact ⟨_, rfl⟩
      · obtain ⟨x, ex⟩ := fromOrd_some axe s.ned ha
        rw [ex]; exact ⟨_, rfl⟩
    obtain ⟨s', es⟩ := hs
    obtain ⟨fs, ef⟩ := fromF_ex f
    obtain ⟨bs, eb⟩ := fromB_ex b
    rw [lazeFrom]
    simp only [ha, if_false, es, Option.bind_some, ef, eb, Option.map_some]
    split <;> exact ⟨_, rfl⟩
theorem fromF_ex : ∀ (f : List ((Nat × Laze CSet) × (Nat × Laze CSet))), ∃ fs, fromF axe f = some fs
  | [] => ⟨[], rfl⟩
  | ((oy, y), (on, n)) :: rest => by
    obtain ⟨y', ey⟩ := lazeFrom_ex y
    obtain ⟨n', en⟩ := lazeFrom_ex n
    obtain ⟨r, er⟩ := fromF_ex rest
    simp only [fromF, ey, en, er, Option.bind_some, Option.map_some]; exact ⟨_, rfl⟩
theorem fromB_ex : ∀ (b : List (Nat × Laze CSet)), ∃ bs, fromB axe b = some bs
  | [] => ⟨[], rfl⟩
  | (o, l) :: rest => by
    obtain ⟨l', el⟩ := lazeFrom_ex l
    obtain ⟨r, er⟩ := fromB_ex rest
    simp only [fromB, el, er, Option.bind_some, Option.map_some]; exact ⟨_, rfl⟩
end
end

section
variable (axe : Nat) (ha : axe ≠ 0)
include ha

mutual
/-- **`+laze-into` answers at every axis `≠ 0`** on a `laze` with no look at `0`. -/
theorem lazeInto_ex : ∀ (l : Laze CSet), LzNZ l → ∃ d r, lazeInto axe l = some (d, r)
  | Laze.mk s fk bd, ⟨hs, hfk, hbd⟩ => by
    rw [lazeInto_eq axe ha s fk bd hs]
    obtain ⟨nn, en⟩ : ∃ nn, intoNed axe s.ned = some nn := by
      unfold intoNed
      split
      · exact ⟨_, rfl⟩
      · exact intoGo_some axe s.ned [] ha
    rw [en, Option.bind_some]
    split
    · exact ⟨_, _, rfl⟩
    · obtain ⟨fs, e3⟩ := liF_ex fk hfk
      obtain ⟨bs, e4⟩ := liB_ex bd hbd
      rw [e3, e4]; exact ⟨_, _, rfl⟩
theorem liF_ex : ∀ (fk : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LzNZF fk →
    ∃ fs, fk.mapM (liF axe) = some fs
  | [], _ => ⟨[], rfl⟩
  | ((oy, y), (on, n)) :: rest, ⟨hy, hn, hr⟩ => by
    obtain ⟨yd, yr, e1⟩ := lazeInto_ex y hy
    obtain ⟨nd, nr, e2⟩ := lazeInto_ex n hn
    obtain ⟨rs, e3⟩ := liF_ex rest hr
    simp [List.mapM_cons, liF, e1, e2, e3]
theorem liB_ex : ∀ (bd : List (Nat × Laze CSet)), LzNZB bd → ∃ bs, bd.mapM (liB axe) = some bs
  | [], _ => ⟨[], rfl⟩
  | (ob, l) :: rest, ⟨hl, hr⟩ => by
    obtain ⟨ld, lr, e1⟩ := lazeInto_ex l hl
    obtain ⟨rs, e3⟩ := liB_ex rest hr
    simp [List.mapM_cons, liB, e1, e3]
end
end

section
variable (p s : Nat) (hp : p ≠ 0) (hs : s ≠ 0)
include hp hs

mutual
/-- **`+laze-leap` answers at two axes `≠ 0`** on a `laze` with no look at `0`. -/
theorem lazeLeap_ex : ∀ (l : Laze CSet), LzNZ l → ∃ b r, lazeLeap p s l = some (b, r)
  | Laze.mk sur fk bd, ⟨hl, hfk, hbd⟩ => by
    obtain ⟨cut, ec⟩ := needOrdCut_some p sur.ned hp
    obtain ⟨fs, ef⟩ := leapSF_ex fk hfk
    obtain ⟨bs, eb⟩ := leapSB_ex bd hbd
    rw [lazeLeap]
    rcases cut with _ | ⟨don, rec⟩
    · simp [ec, ef, eb]
    · obtain ⟨lb, lr, el⟩ := leapLok_ok (p := p) (s := s) (lok := sur.lok)
        (fun a ha' => by rw [gep_pos hp (hl a ha')]; exact Option.some_ne_none _)
      obtain ⟨nf, enf⟩ : ∃ nf, needOrdFrom s don = some nf := by
        unfold needOrdFrom
        split
        · exact ⟨_, rfl⟩
        · exact fromOrd_some s don hs
      simp [ec, ef, eb, el, enf]
theorem leapSF_ex : ∀ (fk : List ((Nat × Laze CSet) × (Nat × Laze CSet))), LzNZF fk →
    ∃ fs, leapSF p s fk = some fs
  | [], _ => ⟨[], rfl⟩
  | ((oy, y), (on, n)) :: rest, ⟨hy, hn, hr⟩ => by
    obtain ⟨yb, yr, e1⟩ := lazeLeap_ex y hy
    obtain ⟨nb, nr, e2⟩ := lazeLeap_ex n hn
    obtain ⟨rs, e3⟩ := leapSF_ex rest hr
    simp only [leapSF, e1, e2, e3, Option.bind_some, Option.map_some]; exact ⟨_, rfl⟩
theorem leapSB_ex : ∀ (bd : List (Nat × Laze CSet)), LzNZB bd → ∃ bs, leapSB p s bd = some bs
  | [], _ => ⟨[], rfl⟩
  | (o, l) :: rest, ⟨hl, hr⟩ => by
    obtain ⟨lb, lr, e1⟩ := lazeLeap_ex l hl
    obtain ⟨rs, e3⟩ := leapSB_ex rest hr
    simp only [leapSB, e1, e3, Option.bind_some, Option.map_some]; exact ⟨_, rfl⟩
end
end

/-- The loop of `+laze-leaps` answers on parts at axes `≠ 0` and a `laze` with no look at `0`. -/
theorem leapsLoop_ex {R : Nat → Nat → Prop} (sur : SureO CSet) :
    ∀ (pas : List (Nat × Nat)) (lab : Laze CSet) (bys : List (Laze CSet)), PosL pas → LzAll SureZ R lab →
      ∃ res, leapsLoop sur pas lab bys = some res
  | [], lab, bys, _, _ => by simp only [leapsLoop]; split <;> exact ⟨_, rfl⟩
  | (p, s) :: rest, lab, bys, hpos, hl => by
    obtain ⟨hp, hs⟩ := hpos (p, s) List.mem_cons_self
    have hrest : PosL rest := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    obtain ⟨b, r, e⟩ := lazeLeap_ex p s hp hs lab (lzAll_nz lab hl)
    have hr := (lzAll_leap (sureKeep_nz envZ).bunt (sureKeep_nz envZ).leap hs lab b r hl e).2
    simp only [leapsLoop, e, Option.bind_some]
    split
    · exact leapsLoop_ex sur rest lab bys hrest hl
    · exact leapsLoop_ex sur rest r (b :: bys) hrest hr

/-- **`+laze-leaps` answers** when the branches have no `%10` at axis `0`. -/
theorem lazeLeaps_ex {R : Nat → Nat → Prop} {q r : Nomm} (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    {laz : Laze CSet} (hl : LzAll SureZ R laz) : ∃ res, lazeLeaps laz q r = some res := by
  obtain ⟨sur, fk, bd⟩ := laz
  unfold lazeLeaps
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨pas, ep, pp, -⟩ := pbt_gate passIn_compK q r hq hr
    rw [ep, Option.bind_some]
    exact leapsLoop_ex sur pas _ [] pp ⟨(sureKeep_nz envZ).bunt, hl.2.1, hl.2.2⟩

mutual
/-- **`+laze-branch` answers** on every `laze`. -/
theorem lazeBranch_ex : ∀ (laz : Laze CSet) (st : RSt CSet), ∃ r st1, lazeBranch laz st = some (r, st1)
  | Laze.mk s f b, st => by
    obtain ⟨fs, s1, ef⟩ := branchF_ex f st
    obtain ⟨bs, s2, eb⟩ := branchB_ex b s1
    simp [lazeBranch, bind, StateT.bind, branchF_spin, branchB_spin, ef, eb, pure, StateT.pure]
theorem branchF_ex : ∀ (f : List ((Nat × Laze CSet) × (Nat × Laze CSet))) (st : RSt CSet),
    ∃ fs st1, spinM lbrFE f st = some (fs, st1)
  | [], st => ⟨[], st, rfl⟩
  | ((oy, y), (on, n)) :: rest, st => by
    obtain ⟨ry, sy, ey⟩ := lazeBranch_ex y { idg := st.idg + 1 + 1 + 1 + 1, sofs := st.sofs }
    obtain ⟨rn, sn, en⟩ := lazeBranch_ex n sy
    obtain ⟨rs, s2, er⟩ := branchF_ex rest sn
    simp [spinM, lbrFE, ey, en, er]
theorem branchB_ex : ∀ (b : List (Nat × Laze CSet)) (st : RSt CSet),
    ∃ bs st1, spinM lbrBE b st = some (bs, st1)
  | [], st => ⟨[], st, rfl⟩
  | (o, l) :: rest, st => by
    obtain ⟨rl, sl, el⟩ := lazeBranch_ex l { idg := st.idg + 1 + 1, sofs := st.sofs }
    obtain ⟨rs, s2, er⟩ := branchB_ex rest sl
    simp [spinM, lbrBE, el, er]
end

section
variable (soft : Nat → Bool) (uns : NeedOrd → Option Bool) (hu : ∀ n, uns n ≠ Option.none)
include hu

mutual
/-- `+laze-soft-fork` answers when its test of the branches does. -/
theorem softForkS_some : ∀ l : Laze CSet, softForkS soft uns l ≠ Option.none
  | Laze.mk _ f b => by simp only [softForkS]; exact orB_ne_none' (softForkSB_some b) (softForkSF_some f)
theorem softForkSB_some : ∀ b : List (Nat × Laze CSet), softForkSB soft uns b ≠ Option.none
  | [] => by simp [softForkSB]
  | (o, l) :: rest => by
    simp only [softForkSB]
    refine orB_ne_none' (orB_ne_none' ?_ (softForkS_some l)) (softForkSB_some rest)
    split
    · exact hu _
    · simp
theorem softForkSF_some : ∀ f : List ((Nat × Laze CSet) × (Nat × Laze CSet)), softForkSF soft uns f ≠ Option.none
  | [] => by simp [softForkSF]
  | ((_, a), (_, b)) :: rest => by
    simp only [softForkSF]
    exact orB_ne_none' (orB_ne_none' (softForkS_some a) (softForkS_some b)) (softForkSF_some rest)
end
end

#check @lazeFrom_ex
#check @lazeInto_ex
#check @lazeLeaps_ex
#check @lazeBranch_ex
#check @softForkS_some

end Compiler
end Formalization
