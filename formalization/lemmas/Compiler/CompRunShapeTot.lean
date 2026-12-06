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

/-! ## Runs that answer -/

/-- **The run `m` answers from `st`**, with `Q` of its value and end state. -/
def Ok {α : Type} (m : SM CSet α) (st : RSt CSet) (Q : α → RSt CSet → Prop) : Prop :=
  ∃ a st1, m st = some (a, st1) ∧ Q a st1

section
variable {α β : Type} {st : RSt CSet}

theorem ok_bind {m : SM CSet α} {f : α → SM CSet β} {Q : α → RSt CSet → Prop} {P : β → RSt CSet → Prop}
    (h : Ok m st Q) (k : ∀ a st1, Q a st1 → Ok (f a) st1 P) : Ok (m >>= f) st P := by
  obtain ⟨a, s1, e1, q⟩ := h
  obtain ⟨b, s2, e2, p⟩ := k a s1 q
  refine ⟨b, s2, ?_, p⟩
  simp only [bind, StateT.bind]
  rw [e1]
  exact e2

theorem ok_mono {m : SM CSet α} {Q P : α → RSt CSet → Prop} (h : Ok m st Q) (k : ∀ a s, Q a s → P a s) :
    Ok m st P := by
  obtain ⟨a, s1, e, q⟩ := h
  exact ⟨a, s1, e, k a s1 q⟩

theorem ok_pure {a : α} {P : α → RSt CSet → Prop} (h : P a st) : Ok (pure a : SM CSet α) st P := ⟨a, st, rfl, h⟩

theorem ok_lift {o : Option α} {a : α} {P : α → RSt CSet → Prop} (e : o = some a) (h : P a st) :
    Ok (shLiftS o : SM CSet α) st P := ⟨a, st, by simp [shLiftS, e], h⟩

theorem ok_idS {P : Nat → RSt CSet → Prop} (h : P st.idg { st with idg := st.idg + 1 }) :
    Ok (idS : SM CSet Nat) st P := ⟨_, _, rfl, h⟩

theorem ok_get {P : RSt CSet → RSt CSet → Prop} (h : P st st) : Ok (get : SM CSet (RSt CSet)) st P :=
  ⟨st, st, rfl, h⟩

theorem ok_putSofs {i : Nat} {P : Unit → RSt CSet → Prop} (h : P () { st with sofs := HoonSet.put st.sofs i }) :
    Ok (putSofs i : SM CSet Unit) st P := ⟨_, _, rfl, h⟩
end

/-! ## The labels of a run -/

/-- The goal of a run whose `laze` (if any) looks at no `0` and pairs its labels by `LabRel lab n`. -/
def GoalL (lab : Nat → Nat) (n : Nat) : GoalS CSet → Prop
  | GoalS.next l => LzAll SureZ (LabRel lab n) l
  | _ => True

/-- **What a run from `st` at `lab` gives**: `idg` grows, and an extension of `lab` above `st.idg`
pairs the labels of the `laze` below the new `idg`; no look at `0`. -/
def RunPost (lab : Nat → Nat) (st : RSt CSet) (l : Laze CSet) (st1 : RSt CSet) : Prop :=
  st.idg ≤ st1.idg ∧ ∃ lab', LabExt lab lab' st.idg ∧ LzAll SureZ (LabRel lab' st1.idg) l

/-- **A run that answers** on every goal of `GoalL`, at every state and `lab`. -/
def RunTot (rp : GoalS CSet → SM CSet (Laze CSet)) : Prop :=
  ∀ goal st lab, GoalL lab st.idg goal → Ok (rp goal) st (RunPost lab st)

theorem lzL_frame {lab lab' : Nat → Nat} {n m : Nat} {l : Laze CSet} (h : LzAll SureZ (LabRel lab n) l)
    (he : LabExt lab lab' n) (hn : n ≤ m) : LzAll SureZ (LabRel lab' m) l := lzAll_mono (labRel_mono he hn) l h

theorem lzL_up {lab : Nat → Nat} {n m : Nat} {l : Laze CSet} (h : LzAll SureZ (LabRel lab n) l) (hn : n ≤ m) :
    LzAll SureZ (LabRel lab m) l := lzL_frame h (labExt_refl lab n) hn

theorem goalL_frame {lab lab' : Nat → Nat} {n m : Nat} : ∀ {g : GoalS CSet}, GoalL lab n g → LabExt lab lab' n →
    n ≤ m → GoalL lab' m g
  | GoalS.next _, h, he, hn => lzL_frame h he hn
  | GoalS.pick, _, _, _ => trivial
  | GoalS.done, _, _, _ => trivial

theorem labExt_down {lab lab' : Nat → Nat} {n m : Nat} (h : LabExt lab lab' m) (hn : n ≤ m) : LabExt lab lab' n :=
  labExt_trans (labExt_refl lab n) h hn

theorem runPost_pre {lab lab1 : Nat → Nat} {st s1 s2 : RSt CSet} {l : Laze CSet} (hm : st.idg ≤ s1.idg)
    (he : LabExt lab lab1 st.idg) (h : RunPost lab1 s1 l s2) : RunPost lab st l s2 := by
  obtain ⟨m1, lab', x, hl⟩ := h
  exact ⟨Nat.le_trans hm m1, lab', labExt_trans he x hm, hl⟩

section
variable {R : Nat → Nat → Prop}

theorem lzL_sure (ned : NeedOrd) : LzAll SureZ R (Laze.mk ⟨ned, HoonSet.empty⟩ [] [] : Laze CSet) :=
  ⟨fun y hy => absurd hy (HoonSet.mem_empty y), trivial, trivial⟩

theorem lzL_noneL : LzAll SureZ R (noneL : Laze CSet) := lzL_sure NeedOrd.none
theorem lzL_thisL : LzAll SureZ R (thisL : Laze CSet) := lzL_sure NeedOrd.this
theorem lzL_nedL (ned : NeedOrd) : LzAll SureZ R (nedL ned : Laze CSet) := lzL_sure ned

theorem lzL_bond (i : Nat) {l : Laze CSet} (h : LzAll SureZ R l) : LzAll SureZ R (Laze.mk SureO.bunt [] [(i, l)]) :=
  lzAll_bond (sureKeep_nz envZ).bunt i h
end

theorem lzL_simple {lab : Nat → Nat} {n : Nat} : ∀ {g : GoalS CSet}, GoalL lab n g →
    LzAll SureZ (LabRel lab n) (simpleS g)
  | GoalS.next _, h => h
  | GoalS.pick, _ => lzL_thisL
  | GoalS.done, _ => lzL_thisL

/-- The post of a run that makes a `laze` with the labels of `lab`. -/
theorem runPost_of {lab : Nat → Nat} {st s1 : RSt CSet} {l : Laze CSet} (hm : st.idg ≤ s1.idg)
    (h : LzAll SureZ (LabRel lab s1.idg) l) : RunPost lab st l s1 :=
  ⟨hm, lab, labExt_refl lab st.idg, h⟩

/-! ## The arms -/

section
variable (env : ShapeEnv) {lab : Nat → Nat} {st : RSt CSet}

/-- **`+laze-past` answers** where `+hinted` does; it keeps the labels. -/
theorem ok_past {laz : Laze CSet} {nom : Nomm} (hp : PureKnown env.pure nom)
    (hl : LzAll SureZ (LabRel lab st.idg) laz) :
    Ok (lazePast env laz nom) st (fun r s1 => st.idg ≤ s1.idg ∧ LzAll SureZ (LabRel lab s1.idg) r) := by
  obtain ⟨h, eh⟩ := Option.ne_none_iff_exists'.mp (hinted_total env.pure nom hp)
  have ex : ∃ r s1, lazePast env laz nom st = some (r, s1) ∧ st.idg ≤ s1.idg := by
    unfold lazePast
    split
    · exact ⟨_, _, rfl, Nat.le_refl _⟩
    · cases h with
      | false => simp [bind, StateT.bind, shLiftS, eh, pure, StateT.pure] <;> first | exact ⟨_, _, ⟨rfl, rfl⟩, Nat.le_refl _⟩ | exact ⟨_, _, ⟨rfl, rfl⟩, Nat.le_succ _⟩
      | true => simp [bind, StateT.bind, shLiftS, eh, idS, pure, StateT.pure] <;> first | exact ⟨_, _, ⟨rfl, rfl⟩, Nat.le_refl _⟩ | exact ⟨_, _, ⟨rfl, rfl⟩, Nat.le_succ _⟩
  obtain ⟨r, s1, e, hm⟩ := ex
  exact ⟨r, s1, e, hm, lzL_up (lzAll_past (sureKeep_nz env).bunt env laz nom st r s1 hl e) hm⟩

/-- **`+laze-past-if` answers** where `+sound` does; it keeps the labels. -/
theorem ok_pastIf {laz : Laze CSet} {nom : Nomm} (hs : SfClosed env.cod 3 nom)
    (hl : LzAll SureZ (LabRel lab st.idg) laz) :
    Ok (lazePastIf env laz nom) st (fun r s1 => st.idg ≤ s1.idg ∧ LzAll SureZ (LabRel lab s1.idg) r) := by
  obtain ⟨b, eb⟩ := Option.ne_none_iff_exists'.mp (soundS_total env hs laz.sure.ned)
  have ex : ∃ r s1, lazePastIf env laz nom st = some (r, s1) ∧ st.idg ≤ s1.idg := by
    unfold lazePastIf
    by_cases hsm : HoonSet.small laz.sure.lok = true
    · cases b <;> simp [hsm, eb, bind, StateT.bind, shLiftS, idS, pure, StateT.pure] <;> first | exact ⟨_, _, ⟨rfl, rfl⟩, Nat.le_refl _⟩ | exact ⟨_, _, ⟨rfl, rfl⟩, Nat.le_succ _⟩
    · simp [hsm, bind, StateT.bind, idS, pure, StateT.pure] <;> first | exact ⟨_, _, ⟨rfl, rfl⟩, Nat.le_refl _⟩ | exact ⟨_, _, ⟨rfl, rfl⟩, Nat.le_succ _⟩
  obtain ⟨r, s1, e, hm⟩ := ex
  exact ⟨r, s1, e, hm, lzL_up (lzAll_pastIf (sureKeep_nz env).bunt env laz nom st r s1 hl e) hm⟩

/-- **`+laze-past-fork` answers** where `+hinted` does; it keeps the labels. -/
theorem ok_pastFork {R : Nat → Nat → Prop} {laz : Laze CSet} {nom : Nomm} (hp : PureKnown env.pure nom)
    (hl : LzAll SureZ R laz) {P : Laze CSet → RSt CSet → Prop} (k : ∀ r, LzAll SureZ R r → P r st) :
    Ok (shLiftS (lazePastFork env laz nom)) st P := by
  obtain ⟨h, eh⟩ := Option.ne_none_iff_exists'.mp (hinted_total env.pure nom hp)
  obtain ⟨r, e⟩ : ∃ r, lazePastFork env laz nom = some r := ⟨_, by unfold lazePastFork; rw [eh]; rfl⟩
  exact ok_lift e (k r (lzAll_pastFork (sureKeep_nz env).bunt env laz nom r hl e))
end

/-- **`+laze-copy` answers** on two `laze`s whose labels pair by one functional `R`, and keeps it. -/
theorem ok_copy {R : Nat → Nat → Prop} (hR : ∀ a b c, R a b → R a c → b = c) {a b : Laze CSet} {st : RSt CSet}
    {P : Laze CSet → RSt CSet → Prop} (ha : LzAll SureZ R a) (hb : LzAll SureZ R b)
    (k : ∀ c, LzAll SureZ R c → P c st) : Ok (shLiftS (lazeCopy a b)) st P := by
  obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 (lazeCopy_some hR a b ha hb)
  exact ok_lift ec (k c (lzAll_copy (sureKeep_nz envZ).uni a b c ha hb ec))

/-- The roll of `+laze-copy` over the `bys` of `+laze-leaps` answers. -/
theorem foldCopy_ex {R : Nat → Nat → Prop} (hR : ∀ a b c, R a b → R a c → b = c) :
    ∀ (bys : List (Laze CSet)) (l : Laze CSet), LzAll SureZ R l → (∀ b ∈ bys, LzAll SureZ R b) →
      ∃ c, bys.foldlM (fun acc b => lazeCopy acc b) l = some c ∧ LzAll SureZ R c
  | [], l, hl, _ => ⟨l, rfl, hl⟩
  | b :: bs, l, hl, hb => by
    obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 (lazeCopy_some hR l b hl (hb b List.mem_cons_self))
    have hc := lzAll_copy (sureKeep_nz envZ).uni l b c hl (hb b List.mem_cons_self) ec
    obtain ⟨d, ed, hd⟩ := foldCopy_ex hR bs c hc (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    exact ⟨d, by simp [List.foldlM_cons, ec, ed], hd⟩

/-- **`+laze-branch` answers**; its labels are fresh: an extension of `lab` above `st.idg` pairs them. -/
theorem ok_branch {R0 : Nat → Nat → Prop} {lab : Nat → Nat} {st : RSt CSet} {laz : Laze CSet}
    (hl : LzAll SureZ R0 laz) :
    Ok (lazeBranch laz) st (fun g s1 => st.idg ≤ s1.idg ∧ ∃ lab', LabExt lab lab' st.idg ∧
      LzAll SureZ (LabRel lab' s1.idg) g.1 ∧ LzAll SureZ (LabRel lab' s1.idg) g.2) := by
  obtain ⟨g, s1, e⟩ := lazeBranch_ex laz st
  obtain ⟨hm, h1, h2⟩ := lzAll_branch laz st g s1 hl e
  have hf : ∀ a b, FreshRel st.idg s1.idg a b →
      LabRel (fun a => if st.idg ≤ a then a + 2 else lab a) s1.idg a b :=
    fun a b h => ⟨h.2.1, by simp [h.1, h.2.2]⟩
  exact ⟨g, s1, e, hm, _, fun a ha => by simp [show ¬ st.idg ≤ a by omega], lzAll_mono hf _ h1,
    lzAll_mono hf _ h2⟩

/-- **`+laze-sect` answers**; its fork's labels are fresh. -/
theorem ok_sect {lab : Nat → Nat} {st : RSt CSet} {l0 l1 : Laze CSet} (h0 : LzAll SureZ (LabRel lab st.idg) l0)
    (h1 : LzAll SureZ (LabRel lab st.idg) l1) :
    Ok (lazeSect l0 l1) st (fun r s1 => st.idg ≤ s1.idg ∧ ∃ lab', LabExt lab lab' st.idg ∧
      LzAll SureZ (LabRel lab' s1.idg) r) := by
  have e : lazeSect l0 l1 st = some (Laze.mk SureO.bunt [((st.idg, l0), (st.idg + 1, l1))] [],
      ⟨st.idg + 1 + 1, st.sofs⟩) := rfl
  have he : LabExt lab (fun a => if a = st.idg then st.idg + 1 else lab a) st.idg :=
    fun a ha => by simp [show a ≠ st.idg by omega]
  refine ⟨_, _, e, by simp only; omega, _, he, ?_⟩
  exact lzAll_sect (sureKeep_nz envZ).bunt l0 l1 st _ _ (lzL_frame h0 he (by simp only; omega))
    (lzL_frame h1 he (by simp only; omega)) ⟨by simp only; omega, by simp⟩ e

/-! ## The cases -/

section
variable {env : ShapeEnv}

/-- `+laze-past` of a `laze`, a run, `+laze-copy`: the tail of most cases. -/
theorem ok_pastRunCopy {rp : GoalS CSet → SM CSet (Laze CSet)} (hp : RunTot rp) {p : Nomm}
    (hpk : PureKnown env.pure p) {gp : GoalS CSet} {lab : Nat → Nat} {st : RSt CSet} (hgp : GoalL lab st.idg gp)
    {lq : Laze CSet} (hl : LzAll SureZ (LabRel lab st.idg) lq) :
    Ok (do
      let lq ← lazePast env lq p
      let lp ← rp gp
      shLiftS (lazeCopy lp lq) : SM CSet (Laze CSet)) st (RunPost lab st) := by
  refine ok_bind (ok_past env hpk hl) ?_
  rintro lq' s2 ⟨m2, hl2⟩
  refine ok_bind (hp gp s2 lab (goalL_frame hgp (labExt_refl _ _) m2)) ?_
  rintro lp s3 ⟨m3, lab2, x2, hl3⟩
  exact ok_copy labRel_fun hl3 (lzL_frame hl2 x2 m3) fun c hc =>
    ⟨by omega, lab2, labExt_down x2 m2, hc⟩

/-- A run, `+laze-past`, a run, `+laze-copy`. -/
theorem ok_tail {rq rp : GoalS CSet → SM CSet (Laze CSet)} (hq : RunTot rq) (hp : RunTot rp) {p : Nomm}
    (hpk : PureKnown env.pure p) {gq gp : GoalS CSet} {lab : Nat → Nat} {st : RSt CSet}
    (hgq : GoalL lab st.idg gq) (hgp : GoalL lab st.idg gp) :
    Ok (do
      let lq ← rq gq
      let lq ← lazePast env lq p
      let lp ← rp gp
      shLiftS (lazeCopy lp lq) : SM CSet (Laze CSet)) st (RunPost lab st) := by
  refine ok_bind (hq gq st lab hgq) ?_
  rintro lq s1 ⟨m1, lab1, x1, hl1⟩
  exact ok_mono (ok_pastRunCopy hp hpk (goalL_frame hgp x1 m1) hl1) fun l s h => runPost_pre m1 x1 h

/-- **The case `[^ *]` under `[%next laz]`.** -/
theorem ok_consNext {rp rq : GoalS CSet → SM CSet (Laze CSet)} (hp : RunTot rp) (hq : RunTot rq) {p q : Nomm}
    (hpp : PureKnown env.pure p) (hpq : PureKnown env.pure q) {laz : Laze CSet} {lab : Nat → Nat}
    {st : RSt CSet} (hl : LzAll SureZ (LabRel lab st.idg) laz) :
    Ok (consNext env rp rq p q laz) st (RunPost lab st) := by
  unfold consNext
  obtain ⟨h, t, e⟩ := lazeSplit_ex laz (lzAll_nz laz hl)
  obtain ⟨hh, ht⟩ := lzAll_split (sureKeep_nz env).split laz hl h t e
  refine ok_bind (ok_lift e (P := fun x s => (h, t) = x ∧ st = s) ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine ok_bind (ok_past env hpq hh) ?_
  rintro hed s1 ⟨m1, hl1⟩
  refine ok_bind (hq (GoalS.next t) s1 lab (lzL_up ht m1)) ?_
  rintro l2 s2 ⟨m2, lab1, x1, hl2⟩
  exact ok_mono (ok_pastRunCopy hp hpp (gp := GoalS.next hed) (lzL_frame hl1 x1 m2) hl2) fun l s h =>
    runPost_pre (Nat.le_trans m1 m2) (labExt_down x1 m1) h

/-- **The end of `%6`**: the branches, `+laze-sect`, `+laze-past-fork`, `+laze-big`, the test,
`+laze-copy`. -/
theorem ok_sixEnd {rp rq rr : GoalS CSet → SM CSet (Laze CSet)} (hp : RunTot rp) (hq : RunTot rq) (hr : RunTot rr)
    {p : Nomm} (hpp : PureKnown env.pure p) {gp gq gr : GoalS CSet} {lab : Nat → Nat} {st : RSt CSet}
    (hgr : GoalL lab st.idg gr) (hgq : GoalL lab st.idg gq) (hgp : GoalL lab st.idg gp) :
    Ok (do
      let l1 ← rr gr
      let l0 ← rq gq
      let lazy ← lazeSect l0 l1
      let lazy ← shLiftS (lazePastFork env lazy p)
      let st ← get
      let lazy := if lazeBig (sofsHas st.sofs) lazy then thisL else lazy
      let lc ← rp gp
      shLiftS (lazeCopy lc lazy) : SM CSet (Laze CSet)) st (RunPost lab st) := by
  refine ok_bind (hr gr st lab hgr) ?_
  rintro l1 s1 ⟨m1, lab1, x1, h1⟩
  refine ok_bind (hq gq s1 lab1 (goalL_frame hgq x1 m1)) ?_
  rintro l0 s2 ⟨m2, lab2, x2, h0⟩
  refine ok_bind (ok_sect h0 (lzL_frame h1 x2 m2)) ?_
  rintro lz s3 ⟨m3, lab3, x3, h3⟩
  refine ok_bind (ok_pastFork env hpp h3 (P := fun r s => s3 = s ∧ LzAll SureZ (LabRel lab3 s3.idg) r)
    fun r hr => ⟨rfl, hr⟩) ?_
  rintro lz' _ ⟨rfl, h4⟩
  refine ok_bind (ok_get (P := fun a b => s3 = a ∧ s3 = b) ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have hbig : LzAll SureZ (LabRel lab3 s3.idg)
      (if lazeBig (sofsHas s3.sofs) lz' = true then thisL else lz') := by
    split
    · exact lzL_thisL
    · exact h4
  have x13 : LabExt lab lab3 st.idg := labExt_trans (labExt_trans x1 x2 m1) x3 (by omega)
  refine ok_bind (hp gp s3 lab3 (goalL_frame hgp x13 (by omega))) ?_
  rintro lc s6 ⟨m6, lab4, x4, h6⟩
  exact ok_copy labRel_fun h6 (lzL_frame hbig x4 m6) fun c hc =>
    ⟨by omega, lab4, labExt_trans x13 x4 (by omega), hc⟩

theorem noneEq_leaf (sur : SureO CSet) (h : sur = SureO.bunt) :
    noneEq (Laze.mk sur [] [] : Laze CSet) = true := by
  subst h; simp [noneEq, noneEqF, noneEqB, SureO.bunt, small_empty]

/-- **The case `%6` under `[%next laz]`** (`sixShape` at a fuel that covers the leaps, `SixDeep`). -/
theorem ok_sixShape {rp rq rr : GoalS CSet → SM CSet (Laze CSet)} (hp : RunTot rp) (hq : RunTot rq)
    (hr : RunTot rr) {p q r : Nomm} (hpp : PureKnown env.pure p) (hq0 : Bake.NoAx0 q) (hr0 : Bake.NoAx0 r)
    (hsq : SfClosed env.cod 3 q) (hsr : SfClosed env.cod 3 r) :
    ∀ (f : Nat) (laz : Laze CSet) (st : RSt CSet) (lab : Nat → Nat), SixDeep q r f laz →
      LzAll SureZ (LabRel lab st.idg) laz → Ok (sixShape env rp rq rr p q r f laz) st (RunPost lab st)
  | 0, laz, st, lab, hd, _ => by simp [SixDeep] at hd
  | f + 1, laz, st, lab, hd, hl => by
    simp only [sixShape]
    obtain ⟨lep, elep⟩ := lazeLeaps_ex hq0 hr0 hl
    refine ok_bind (ok_lift elep (P := fun x s => lep = x ∧ st = s) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    rcases lep with _ | ⟨rest, bys⟩
    · obtain ⟨sur, fk, bd⟩ := laz
      cases hne : noneEq (Laze.mk SureO.bunt fk bd : Laze CSet) with
      | true =>
        simp only [Laze.fork, Laze.bond, Laze.sure, hne, Bool.not_true, Bool.false_eq_true, if_false]
        unfold sixBranch
        exact ok_sixEnd hp hq hr hpp ⟨hl.1, trivial, trivial⟩ ⟨hl.1, trivial, trivial⟩ trivial
      | false =>
        simp only [Laze.fork, Laze.bond, Laze.sure, hne, Bool.not_false, if_true]
        refine ok_bind (ok_get (P := fun a b => st = a ∧ st = b) ⟨rfl, rfl⟩) ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine ok_bind (Q := fun _ s => st = s) ?_ ?_
        · split
          · exact ok_pure rfl
          · obtain ⟨v, ev⟩ := Option.ne_none_iff_exists'.mp (softForkS_some _ _ (unsS_total env hsq hsr) _)
            exact ok_lift ev rfl
        rintro kv _ rfl
        cases kv with
        | true =>
          simp only [if_true]
          obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by have := hd.1; omega⟩
          simp only [sixShape]
          refine ok_bind (ok_lift (show lazeLeaps (thisL : Laze CSet) q r = some Option.none from rfl)
            (P := fun x s => Option.none = x ∧ st = s) ⟨rfl, rfl⟩) ?_
          rintro _ _ ⟨rfl, rfl⟩
          simp only [thisL, Laze.fork, Laze.bond, Laze.sure, noneEq_leaf SureO.bunt rfl, Bool.not_true,
            Bool.false_eq_true, if_false]
          unfold sixBranch
          exact ok_sixEnd hp hq hr hpp lzL_thisL lzL_thisL trivial
        | false =>
          simp only [Bool.false_eq_true, if_false]
          unfold sixFork
          refine ok_bind (ok_branch (lab := lab) hl) ?_
          rintro ⟨g0, g1⟩ s1 ⟨m1, lab1, x1, h0, h1⟩
          exact ok_mono (ok_sixEnd hp hq hr hpp h1 h0 lzL_thisL) fun l s h => runPost_pre m1 x1 h
    · obtain ⟨hrest, hbys⟩ := lzAll_leaps (sureKeep_nz env).bunt (sureKeep_nz env).leap hl elep
      refine ok_bind (ok_sixShape hp hq hr hpp hq0 hr0 hsq hsr f rest st lab (hd.2 rest bys elep) hrest) ?_
      rintro l0 s1 ⟨m1, lab1, x1, h1⟩
      obtain ⟨c, ec, hc⟩ := foldCopy_ex labRel_fun bys l0 h1 (fun b hb => lzL_frame (hbys b hb) x1 m1)
      exact ok_lift ec ⟨m1, lab1, x1, hc⟩
end

/-! ## The run -/

section
variable (env : ShapeEnv) (cod : Noun) {Q : Nomm → Nomm → Bell → Option Noun → Option Nomm → Prop}
  {Qm : Bell → Option Noun → Prop}
  (hQ : ∀ p q b k sup, Q p q b k sup → memoNeed k (env.need b) ≠ Option.none ∧
    (k = Option.none → SfClosed env.cod 3 (made p sup) ∧ b.less ≠ Sock.void))
  (hQm : ∀ b k, Qm b k → meanKonstS env b k = some false → env.need b ≠ Option.none)
include hQ hQm

/-- **`+run-shape` ANSWERS** (the model `runShape`), at every nomm of the class the sweep states give
(`RsClsF`, `CallCode`, the per-call facts `ShapeOKQT Q Qm` with `hQ`, `hQm`, `NoAx0`), every `sup`,
every state and every goal with no look at `0` whose forks pair their labels by `LabRel lab st.idg`:
the run ends with its labels paired by an extension of `lab` above `st.idg` (`RunTot`). -/
theorem runShape_tot : ∀ (n : Nomm) (sup : Option Nomm), RsClsF env cod n → CallCode cod (shapeCE env) n →
    ShapeOKQT Q Qm sup n → Bake.NoAx0 n → RunTot (runShape env sup n)
  | Nomm.n0 a, sup, _, _, _, _ => fun goal st lab hg => by
    simp only [runShape]
    by_cases h0 : a = 0
    · rw [if_pos h0]; exact ok_pure (runPost_of (Nat.le_refl _) lzL_noneL)
    rw [if_neg h0]
    by_cases h1 : a = 1
    · rw [if_pos h1]; exact ok_pure (runPost_of (Nat.le_refl _) (lzL_simple hg))
    rw [if_neg h1]
    obtain ⟨l', e⟩ := lazeFrom_ex a (by omega) (simpleS goal)
    exact ok_lift e (runPost_of (Nat.le_refl _) (lzAll_from a ((sureKeep_nz env).frm a) _ (lzL_simple hg) l' e))
  | Nomm.n1 _, sup, _, _, _, _ => fun goal st lab hg => by
    simp only [runShape]; exact ok_pure (runPost_of (Nat.le_refl _) lzL_noneL)
  | Nomm.n3 p, sup, hc, hcc, hok, hax => fun goal st lab hg => by
    have ih := runShape_tot p sup hc hcc hok hax
    cases goal with
    | next l =>
      by_cases hn : noneEq l = true
      · simp only [runShape, hn, if_true]; exact ih _ st lab hg
      · simp only [runShape, hn]; exact ih _ st lab lzL_thisL
    | pick => simp only [runShape]; exact ih _ st lab lzL_thisL
    | done => simp only [runShape]; exact ih _ st lab lzL_thisL
  | Nomm.n4 p, sup, hc, hcc, hok, hax => fun goal st lab hg => by
    simp only [runShape]; exact runShape_tot p sup hc hcc hok hax _ st lab lzL_thisL
  | Nomm.n7 p q, sup, ⟨hp, hq⟩, ⟨cp, cq⟩, ⟨op, oq⟩, ⟨ap, aq⟩ => fun goal st lab hg => by
    simp only [runShape]
    refine ok_bind (runShape_tot q (some p) hq cq oq aq goal st lab hg) ?_
    rintro l s1 ⟨m1, lab1, x1, h1⟩
    exact ok_mono (runShape_tot p sup hp cp op ap (GoalS.next l) s1 lab1 h1) fun l' s h => runPost_pre m1 x1 h
  | Nomm.cons p q, sup, ⟨hp, hq⟩, ⟨cp, cq⟩, ⟨op, oq⟩, ⟨ap, aq⟩ => fun goal st lab hg => by
    have ihp := runShape_tot p sup hp cp op ap
    have ihq := runShape_tot q sup hq cq oq aq
    have pp := pureKnown_of_callCode cod env p cp
    have pq := pureKnown_of_callCode cod env q cq
    cases goal with
    | next laz => simp only [runShape]; exact ok_consNext ihp ihq pp pq hg
    | done => simp only [runShape]; exact ok_consNext ihp ihq pp pq lzL_thisL
    | pick => simp only [runShape]; exact ok_tail ihq ihp pp lzL_noneL lzL_noneL
  | Nomm.n5 p q, sup, ⟨hp, hq⟩, ⟨cp, cq⟩, ⟨op, oq⟩, ⟨ap, aq⟩ => fun goal st lab hg => by
    simp only [runShape]
    exact ok_tail (runShape_tot q sup hq cq oq aq) (runShape_tot p sup hp cp op ap)
      (pureKnown_of_callCode cod env p cp) lzL_thisL lzL_thisL
  | Nomm.n12 p q, sup, ⟨hp, hq, cp, cq⟩, _, ⟨op, oq⟩, ⟨ap, aq⟩ => fun goal st lab hg => by
    simp only [runShape]
    exact ok_tail (runShape_tot q sup hq cq oq aq) (runShape_tot p sup hp cp op ap)
      (pureKnown_of_callCode cod env p cp) lzL_thisL lzL_thisL
  | Nomm.n2 p q Option.none, sup, ⟨hp, hq⟩, ⟨_, cp, cq⟩, ⟨op, oq⟩, ⟨ap, aq⟩ => fun goal st lab hg => by
    simp only [runShape]
    exact ok_tail (runShape_tot q sup hq cq oq aq) (runShape_tot p sup hp cp op ap)
      (pureKnown_of_callCode cod env p cp) lzL_thisL lzL_thisL
  | Nomm.n2 p q (some (b, k)), sup, ⟨hp, hq⟩, hcc, ⟨oQ, op, oq⟩, ⟨ap, aq⟩ => fun goal st lab hg => by
    have ihp := runShape_tot p sup hp hcc.2.1 op ap
    have ihq := runShape_tot q sup hq hcc.2.2 oq aq
    obtain ⟨hpb, pp, pq⟩ := pureKnown_of_callCode cod env _ hcc
    obtain ⟨pu, epu⟩ := Option.ne_none_iff_exists'.mp hpb
    obtain ⟨hneed, hsoft⟩ := hQ p q b k sup oQ
    rw [runShape_n2d]
    refine ok_bind (ok_lift epu (P := fun x s => pu = x ∧ st = s) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine ok_bind (Q := RunPost lab st) ?_ ?_
    · unfold rsdFolM
      split
      · exact ok_pure (runPost_of (Nat.le_refl _) lzL_noneL)
      · exact ihq _ st lab lzL_noneL
    rintro lf s1 ⟨m1, lab1, x1, h1⟩
    refine ok_bind (ok_past env pp h1) ?_
    rintro lf' s2 ⟨m2, h2⟩
    refine ok_bind (Q := RunPost lab1 s2) ?_ ?_
    · unfold rsdSubM
      split
      · exact ihp _ s2 lab1 lzL_noneL
      · unfold rsdNdM
        refine ok_bind (Q := fun ned s => s2 = s) ?_ ?_
        · unfold rsdNedM
          split
          · exact ok_pure rfl
          · rename_i hk
            have hmn : memoNeed k (env.need b) = env.need b := by
              rcases k with _ | (_ | ⟨x, y⟩)
              · rfl
              · rfl
              · exact absurd rfl (hk x y)
            obtain ⟨nb, enb⟩ := Option.ne_none_iff_exists'.mp (hmn ▸ hneed)
            exact ok_lift enb rfl
        rintro ned _ rfl
        obtain ⟨sv, esv⟩ := Option.ne_none_iff_exists'.mp
          (softTest_total env p q b k ned (if env.jet b then NeedOrd.none else env.sure b) sup
            (fun hk0 => ⟨(hsoft hk0).1, (hsoft hk0).2, pp, pq⟩))
        refine ok_bind (ok_lift esv (P := fun x s => sv = x ∧ s2 = s) ⟨rfl, rfl⟩) ?_
        rintro _ _ ⟨rfl, rfl⟩
        cases sv with
        | false => exact ihp _ s2 lab1 (lzL_nedL ned)
        | true =>
          refine ok_bind (ok_idS (P := fun i s => s.idg = s2.idg + 1) rfl) ?_
          rintro i s3 m3
          refine ok_bind (ok_putSofs (P := fun _ s => s.idg = s2.idg + 1) m3) ?_
          rintro _ s4 m4
          exact ok_mono (ihp _ s4 lab1 (lzL_bond _ (lzL_nedL ned))) fun l s h =>
            runPost_pre (by omega) (labExt_refl _ _) h
    rintro ls s3 ⟨m3, lab2, x2, h3⟩
    exact ok_copy labRel_fun h3 (lzL_frame h2 x2 m3) fun c hc =>
      ⟨by omega, lab2, labExt_trans x1 x2 (by omega), hc⟩
  | Nomm.n6 p q r, sup, ⟨hp, hq, hr, hq0, hr0, hsq, hsr⟩, ⟨cp, cq, cr⟩, ⟨op, oq, or⟩, ⟨ap, aq, ar⟩ =>
    fun goal st lab hg => by
    have ihp := runShape_tot p sup hp cp op ap
    have ihq := runShape_tot q sup hq cq oq aq
    have ihr := runShape_tot r sup hr cr or ar
    have pp := pureKnown_of_callCode cod env p cp
    cases goal with
    | next laz =>
      simp only [runShape]
      exact ok_sixShape ihp ihq ihr pp hq0 hr0 hsq hsr sixFuel laz st lab (sixDeep_noAx0 hq0 hr0 laz) hg
    | pick => simp only [runShape]; unfold sixBranch; exact ok_sixEnd ihp ihq ihr pp trivial trivial trivial
    | done => simp only [runShape]; unfold sixBranch; exact ok_sixEnd ihp ihq ihr pp trivial trivial trivial
  | Nomm.n10 a v q, sup, ⟨hv, hq⟩, ⟨cv, cq⟩, ⟨ov, oq⟩, ⟨ha, av, aq⟩ => fun goal st lab hg => by
    have ihv := runShape_tot v sup hv cv ov av
    have ihq := runShape_tot q sup hq cq oq aq
    have pv := pureKnown_of_callCode cod env v cv
    have pq := pureKnown_of_callCode cod env q cq
    simp only [runShape]
    obtain ⟨don, rec, e⟩ := lazeInto_ex a ha (simpleS goal) (lzAll_nz _ (lzL_simple hg))
    obtain ⟨hd, hr⟩ := lzAll_into a ((sureKeep_nz env).into a) _ (lzL_simple hg) don rec e
    refine ok_bind (ok_lift e (P := fun x s => (don, rec) = x ∧ st = s) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine ok_bind (ok_past env pv hr) ?_
    rintro rec' s1 ⟨m1, h1⟩
    refine ok_bind (ihv (GoalS.next don) s1 lab (lzL_up hd m1)) ?_
    rintro lDon s2 ⟨m2, lab1, x1, h2⟩
    exact ok_mono (ok_pastRunCopy ihq pq (gp := GoalS.next rec') (lzL_frame h1 x1 m2) h2) fun l s h =>
      runPost_pre (by omega) (labExt_down x1 m1) h
  | Nomm.n11s tag q body, sup, ⟨hq, hsq⟩, cq, oq, aq => fun goal st lab hg => by
    have ihq := runShape_tot q sup hq cq oq aq
    simp only [runShape]
    split
    · exact ihq goal st lab hg
    · refine ok_bind (ok_pastIf env hsq (lzL_simple hg)) ?_
      rintro gol s1 ⟨m1, h1⟩
      refine ok_bind (ihq (GoalS.next gol) s1 lab h1) ?_
      rintro lf s2 ⟨m2, lab1, x1, h2⟩
      refine ok_bind (ok_idS (P := fun i s => s.idg = s2.idg + 1) rfl) ?_
      rintro i s3 m3
      exact ok_pure ⟨by omega, lab1, labExt_down x1 m1, lzL_bond _ (lzL_up h2 (by omega))⟩
  | Nomm.n11d tag h q body, sup, ⟨hh, hq, hsq⟩, ⟨ch, cq⟩, ⟨oh, oq⟩, ⟨ah, aq⟩ => fun goal st lab hg => by
    have ihh := runShape_tot h sup hh ch oh ah
    have ihq := runShape_tot q sup hq cq oq aq
    have ph := pureKnown_of_callCode cod env h ch
    simp only [runShape]
    split
    · refine ok_bind (ihq goal st lab hg) ?_
      rintro lf s1 ⟨m1, lab1, x1, h1⟩
      split
      · exact ok_pure ⟨m1, lab1, x1, h1⟩
      · exact ok_mono (ok_pastRunCopy ihh ph (gp := GoalS.next noneL) lzL_noneL h1) fun l s hh =>
          runPost_pre m1 x1 hh
    · refine ok_bind (ok_pastIf env hsq (lzL_simple hg)) ?_
      rintro gol s1 ⟨m1, h1⟩
      refine ok_bind (ihq (GoalS.next gol) s1 lab h1) ?_
      rintro lf s2 ⟨m2, lab1, x1, h2⟩
      refine ok_bind (ok_idS (P := fun i s => s.idg = s2.idg + 1) rfl) ?_
      rintro i s3 m3
      refine ok_bind (ihh (GoalS.next thisL) s3 lab1 lzL_thisL) ?_
      rintro lt s4 ⟨m4, lab2, x2, h4⟩
      exact ok_copy labRel_fun h4 (lzL_frame (lzL_bond _ (lzL_up h2 (by omega))) x2 m4) fun c hc =>
        ⟨by omega, lab2, labExt_trans (labExt_down x1 m1) x2 (by omega), hc⟩
  | Nomm.mean p b q body k, sup, ⟨hp, hq, hsq, cp, cq, hmp, hsp⟩, _, ⟨oQm, op, oq⟩, ⟨ap, aq⟩ =>
    fun goal st lab hg => by
    have ihp := runShape_tot p sup hp cp op ap
    have ihq := runShape_tot q sup hq cq oq aq
    rw [runShape_mean]
    refine ok_bind (ok_pastIf env hsq (lzL_simple hg)) ?_
    rintro gol s1 ⟨m1, h1⟩
    refine ok_bind (ihq (GoalS.next gol) s1 lab h1) ?_
    rintro lf s2 ⟨m2, lab1, x1, h2⟩
    refine ok_bind (ok_idS (P := fun i s => s.idg = s2.idg + 1) rfl) ?_
    rintro i s3 m3
    refine ok_bind (Q := fun ned s => s3 = s) ?_ ?_
    · unfold rsmNedM
      obtain ⟨kon, ekon⟩ : ∃ kon, meanKonstS env b k = some kon := by
        rcases k with _ | kk
        · exact ⟨false, rfl⟩
        · obtain ⟨V, pu, -, -, hpu⟩ := hmp (by simp)
          exact ⟨pu, by simp [meanKonstS, hpu]⟩
      refine ok_bind (ok_lift ekon (P := fun x s => kon = x ∧ s3 = s) ⟨rfl, rfl⟩) ?_
      rintro _ _ ⟨rfl, rfl⟩
      cases kon with
      | true => exact ok_pure rfl
      | false =>
        obtain ⟨nb, enb⟩ := Option.ne_none_iff_exists'.mp (hQm b k oQm ekon)
        exact ok_lift enb rfl
    rintro ned _ rfl
    refine ok_bind (Q := fun la s => s3.idg ≤ s.idg ∧ ∀ R, LzAll SureZ R la) ?_ ?_
    · unfold rsmArgM
      obtain ⟨sv, esv⟩ := Option.ne_none_iff_exists'.mp (soundS_total env hsp ned)
      refine ok_bind (ok_lift esv (P := fun x s => sv = x ∧ s3 = s) ⟨rfl, rfl⟩) ?_
      rintro _ _ ⟨rfl, rfl⟩
      cases sv with
      | true => exact ok_pure ⟨Nat.le_refl _, fun R => lzL_nedL ned⟩
      | false =>
        refine ok_bind (ok_idS (P := fun j s => s.idg = s3.idg + 1) rfl) ?_
        rintro j s4 m4
        refine ok_bind (ok_putSofs (P := fun _ s => s.idg = s3.idg + 1) m4) ?_
        rintro _ s5 m5
        exact ok_pure ⟨by omega, fun R => lzL_bond _ (lzL_nedL ned)⟩
    rintro la s4 ⟨m4, h4⟩
    refine ok_bind (ihp (GoalS.next la) s4 lab1 (h4 _)) ?_
    rintro lt s5 ⟨m5, lab2, x2, h5⟩
    exact ok_copy labRel_fun h5 (lzL_frame (lzL_bond _ (lzL_up h2 (by omega))) x2 m5) fun c hc =>
      ⟨by omega, lab2, labExt_trans (labExt_down x1 m1) x2 (by omega), hc⟩

/-- **`+run-shape` answers from `%done` at the start state**: the form `SweepRunTotal` asks. -/
theorem runShape_done_some {n : Nomm} (hc : RsClsF env cod n) (hcc : CallCode cod (shapeCE env) n)
    (hok : ShapeOKQT Q Qm Option.none n) (hax : Bake.NoAx0 n) :
    (runShape (S := CSet) env Option.none n GoalS.done rsSt0).isSome = true := by
  obtain ⟨l, st1, e, -⟩ := runShape_tot env cod hQ hQm n Option.none hc hcc hok hax GoalS.done rsSt0 id trivial
  rw [e]; rfl
end

#check @lazeFrom_ex
#check @lazeInto_ex
#check @lazeLeaps_ex
#check @lazeBranch_ex
#check @softForkS_some
#check @Ok
#check @RunTot
#check @RunPost
#check @ok_sixShape
#check @runShape_tot
#check @runShape_done_some
#print axioms runShape_tot
#print axioms runShape_done_some

end Compiler
end Formalization
