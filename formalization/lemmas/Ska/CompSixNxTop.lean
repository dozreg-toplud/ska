import lemmas.Ska.CompSixNxRun

/-!
# A `%6` under `%next` inside a parent, and the top

README Gaps 12.36, steps 3 and 4.  Written by `tools/gen/sixnxt.py` (with
`sixnxt_head.lean`, `sixnxt_tail.lean`); do not edit by hand.

* `RunTE` (every run under `%next sur th`, a goal with no entry, from a
  state with the premises of `LOKSE.run`, meets `RunOKLT`), `six_nextT`
  (phase S: the `%6` meets `RunTE`, from `six_nextGB`).
* `four_doneT`, `three_doneT` (generated from `four_doneB`, `three_doneB`):
  `[4 p]` and `[3 p]` under `%done` run their operand under `%next
  (lazy-from-reg r)`, a goal with no entry; from `RunTE` of the operand they
  meet `RunOKGB` of the operand's unwrapped need, with `WalkEq` to the real
  one, which `finishLUC_contractGBW` reads at the top.
* `fourSix_contract`, `threeSix_contract`: the whole-subject code of
  `[4 [6 [3 [0 2]] [0 3] [1 0]]]` and `[3 [6 [3 [0 2]] [0 3] [1 0]]]` meets
  both halves of the contract, with `#guard`s that the code exists and
  agrees with `+mink` on the 24 subjects of `CompSixLSCheck.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

local macro "romega" : tactic =>
  `(tactic| first | omega | (simp only [emitted_re, emitted_bo] at *; omega) | (dsimp only at *; omega))

/-- **Every run at a goal with no entry meets `RunOKLT`**, from a state
with the premises of `LOKSE.run`. -/
abbrev RunTE (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {sur : Sure S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    1 ≤ th.there → th.there < g0.bo → th.args = [] → Distinct sur.ned →
    (∀ x, NMem sur.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) → Clean sur.ned →
    runLC env sup nm (CGoalL.next (ofSure sur) th) region g0 = some (nex, g1) →
    ∃ Q, RunOKLT (Map := Map) lib N P f (ofSure sur) th Q false g0 g1 nex

/-- **Phase S: `[6 c a b]` meets `RunTE`** (`six_nextGB`, `RunOKGB.toLS`). -/
theorem six_nextT (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {fc fa fb : Noun} {c a b : Nomm}
    {kc ka kb : Nat} (Hc : PickD (S := S) (Map := Map) lib N env P fc c kc) (Fc : PickF (S := S) (Map := Map) env c)
    (Ha : SixN (S := S) (Map := Map) lib N env P fa a ka) (Hb : SixN (S := S) (Map := Map) lib N env P fb b kb)
    (hk : 5 + ka + kb ≤ lazyMax) :
    RunTE (S := S) (Map := Map) lib N env P (n4 (A 6) fc fa fb) (Nomm.n6 c a b) := by
  intro sup sur th region g0 g1 nex hcount b0 d0 hu hcl hcb h1 h2 hta hsd hsl hcs hr
  obtain ⟨nexU, eth, unw, t1, R⟩ := six_nextGB lib env Hc Fc Ha Hb hk hcount b0 d0 hu hcl hcb h1 h2 hta hsd hsl
    hcs hr
  exact ⟨noWit, nexU, eth, unw, t1, R.toLS⟩

/-- (Generated from `four_doneB`.) **`[4 p]` under `%done` with an operand of `RunTE`**: the operand's
`RunOKLT` read on its unwrapped need, `RunOKLB.toGB`, `unaryGB_ok`. -/
theorem four_doneT (lib : Lib) {N : Needs} {p : Nomm} {env : CallEnv} {P : Noun → Prop} {f fb : Noun}
    (Sp : RunTE (S := S) (Map := Map) lib N env P fb p) (M : MinkC4 lib P f fb) {sup : Option Nomm}
    {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} (hcount : sixCount p ≤ 255) (b0 : 1 ≤ g0.bo)
    (d0 : g0.drop = false) (hu : UpBelow g0) (hcl0 : Clear g0) (hcb : CondBelow g0)
    (h : runLC env sup (Nomm.n4 p) CGoalL.done region g0 = some (nex, g1)) :
    ∃ nexU : NextL S, nexU.th = nex.th ∧ WalkEq (Map := Map) nex.laz nexU.laz ∧
      RunOKGB lib N P f (CGoal.done : CGoal S) g0 g1 nexU := by
  obtain ⟨g', h, E, GU, hc, -, hre, hbo, hd, hfr, hfix, hblk⟩ := four_done_pre (goal := CGoal.done) rfl d0 hu hcb h
  have e0 : ∀ a : Nat, entries (ofSure (lazyReg a : Sure S)) = [] := fun a => entries_ofSure _
  obtain ⟨Qp, nexU, eth, unw, -, Rp⟩ := Sp (sur := lazyReg _) (th := jmp0 _) hcount
    (by omega) hd (GU.up hu) (hcl0.growU GU) (CondFresh.below (condFresh_of_eq (by omega) hc) hcb)
    (by simp only [jmp0]; omega) (by simp only [jmp0]; omega) rfl trivial
    (fun r hr => by
      simp only [lazyReg, ofSure, NMem] at hr; subst hr
      exact ⟨by omega, by rw [hc]; exact condBelow_none hcb (by omega)⟩)
    trivial h
  have RG := Rp.toRunOKLB.toGB (fun r hr => by
    simp only [lazyReg, NMem] at hr; subst hr; omega)
  refine ⟨nexU, eth, unw.walkEq, ?_⟩
  exact unaryGB_ok M E GU hc ⟨Nat.le_succ _, by omega⟩ (by omega) hfr RG hfix hblk

/-- (Generated from `three_doneB`.) **`[3 p]` under `%done` with an operand of `RunTE`**. -/
theorem three_doneT (lib : Lib) {N : Needs} {p : Nomm} {env : CallEnv} {P : Noun → Prop} {f fb : Noun}
    (Sp : RunTE (S := S) (Map := Map) lib N env P fb p) (M : MinkC3 lib P f fb) {sup : Option Nomm}
    {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} (hcount : sixCount p ≤ 255) (b0 : 1 ≤ g0.bo)
    (d0 : g0.drop = false) (hu : UpBelow g0) (hcl0 : Clear g0) (hcb : CondBelow g0)
    (h : runLC env sup (Nomm.n3 p) CGoalL.done region g0 = some (nex, g1)) :
    ∃ nexU : NextL S, nexU.th = nex.th ∧ WalkEq (Map := Map) nex.laz nexU.laz ∧
      RunOKGB lib N P f (CGoal.done : CGoal S) g0 g1 nexU := by
  obtain ⟨g', a, o, h, E, GU, hc, -, ha, ho0, ho, hd, hfr, hfix, hblk⟩ := three_done_pre (goal := CGoal.done) rfl b0 d0 hu hcb h
  have e0 : ∀ a : Nat, entries (ofSure (lazyReg a : Sure S)) = [] := fun a => entries_ofSure _
  obtain ⟨Qp, nexU, eth, unw, -, Rp⟩ := Sp (sur := lazyReg _) (th := jmp0 _) hcount
    (by omega) hd (GU.up hu) (hcl0.growU GU) (CondFresh.below (condFresh_of_eq E.1 hc) hcb)
    (by simp only [jmp0]; omega) (by simp only [jmp0]; omega) rfl trivial
    (fun r hr => by
      simp only [lazyReg, ofSure, NMem] at hr; subst hr
      exact ⟨ha.2, by rw [hc]; exact condBelow_none hcb ha.1⟩)
    trivial h
  have RG := Rp.toRunOKLB.toGB (fun r hr => by
    simp only [lazyReg, NMem] at hr; subst hr; exact ha.2)
  refine ⟨nexU, eth, unw.walkEq, ?_⟩
  exact unaryGTB_ok (T := fun _ => wutTone) wutTone_keep M.fwd M.bwd E GU hc ha ho hfr RG hfix hblk

/-! ## The top -/

/-- `[6 [3 [0 2]] [0 3] [1 0]]` meets `RunTE`: the test `pickD_three2`,
`pickF_pure`, the branches `sixN_of_uok`. -/
theorem six3N_runTE (lib : Lib) {N : Needs} (env : CallEnv) (P : Noun → Prop) :
    RunTE (S := S) (Map := Map) lib N env P (n4 (A 6) (n2 (A 3) (slot 2)) (slot 3) (quote (A 0)))
      (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n0 3) (Nomm.n1 (A 0))) :=
  six_nextT lib env (pickD_three2 lib env P) (pickF_pure env rfl rfl)
    (sixN_of_uok lib env (uok_x lib (fragX_n0 (by decide)))
      (fun s hs gul tm r => mink_pure (codeOK_none lib) rfl ((CallTreeA.n0 3).annot P) hs gul tm r) rfl)
    (sixN_of_uok lib env (uok_x lib (FragX.frag (nm := Nomm.n1 (A 0)) fun _ => trivial))
      (fun s hs gul tm r => mink_pure (codeOK_none lib) rfl ((CallTreeA.n1 (A 0)).annot P) hs gul tm r) rfl)
    (by decide)

/-- **`[4 [6 [3 [0 2]] [0 3] [1 0]]]` meets both halves of the contract**:
a `%6` under `%next`, the operand of `%4`. -/
theorem fourSix_contract (lib : Lib) (env : CallEnv) {c : Straight Map}
    (hc : finishLUC (S := S) (Map := Map) env
      (Nomm.n4 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n0 3) (Nomm.n1 (A 0)))) = some c)
    (N : Needs) : c.need = NeedOrd.this ∧ ∀ s,
      ContractFwd lib N s (n2 (A 4) (n4 (A 6) (n2 (A 3) (slot 2)) (slot 3) (quote (A 0)))) [s] c ∧
      ContractBwd lib N s (n2 (A 4) (n4 (A 6) (n2 (A 3) (slot 2)) (slot 3) (quote (A 0)))) [s] c :=
  have H := finishLUC_contractGBW (S := S) (Map := Map) lib (P := fun _ => True) N
    (fun hr => four_doneT lib (six3N_runTE lib env _) (minkC4_four lib _ _) (by decide) (by simp [gen0]) rfl
      upBelow_gen0 clear_gen0 condBelow_gen0 hr) hc
  ⟨H.1, fun s => H.2 s trivial⟩

/-- **`[3 [6 [3 [0 2]] [0 3] [1 0]]]` meets both halves of the contract**:
a `%6` under `%next`, the operand of `%3`. -/
theorem threeSix_contract (lib : Lib) (env : CallEnv) {c : Straight Map}
    (hc : finishLUC (S := S) (Map := Map) env
      (Nomm.n3 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n0 3) (Nomm.n1 (A 0)))) = some c)
    (N : Needs) : c.need = NeedOrd.this ∧ ∀ s,
      ContractFwd lib N s (n2 (A 3) (n4 (A 6) (n2 (A 3) (slot 2)) (slot 3) (quote (A 0)))) [s] c ∧
      ContractBwd lib N s (n2 (A 3) (n4 (A 6) (n2 (A 3) (slot 2)) (slot 3) (quote (A 0)))) [s] c :=
  have H := finishLUC_contractGBW (S := S) (Map := Map) lib (P := fun _ => True) N
    (fun hr => three_doneT lib (six3N_runTE lib env _) (minkC3_three lib _ _) (by decide) (by simp [gen0]) rfl
      upBelow_gen0 clear_gen0 condBelow_gen0 hr) hc
  ⟨H.1, fun s => H.2 s trivial⟩

/-- **A test that begins under `%pick` with the block `[brn re z o]`** (the
indirect call, `[0 axe]`) and whose need has no entries meets `PickF`
(`runLC_pick_next`, `noEnt_of_noEntF`). -/
theorem pickF_of_next (env : CallEnv) {nm : Nomm}
    (hs : (∃ p q, nm = Nomm.n2 p q Option.none) ∨ (∃ ax, 1 ≤ ax ∧ nm = Nomm.n0 ax)) (hn : NoEntF nm) :
    PickF (S := S) (Map := Map) env nm := by
  intro sup z o region g0 g1 nex h
  rw [runLC_pick_next env sup hs z o region g0] at h
  exact entries_nil_flat (noEnt_of_noEntF (S := S) (Map := Map) env hn
    (goal := CGoal.next (lazyReg g0.re) (jmp0 g0.bo)) trivial h)

/-- `[6 [2 [0 3] [0 2]] [0 3] [1 0]]`, a calling test, meets `RunTE`: the
test `pickD_of_pickTree`, `pickF_of_next`. -/
theorem six2N_runTE (lib : Lib) {N : Needs} (env : CallEnv) (P : Noun → Prop) :
    RunTE (S := S) (Map := Map) lib N env P (n4 (A 6) (n3 (A 2) (slot 3) (slot 2)) (slot 3) (quote (A 0)))
      (Nomm.n6 (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none) (Nomm.n0 3) (Nomm.n1 (A 0))) :=
  six_nextT lib env
    (pickD_of_pickTree lib env (PickTree.ind (CallTreeA.n0 3) (CallTreeA.n0 2))
      (NoEntF.ind rfl rfl (NoEntF.pure rfl rfl)))
    (pickF_of_next env (Or.inl ⟨_, _, rfl⟩) (NoEntF.ind rfl rfl (NoEntF.pure rfl rfl)))
    (sixN_of_uok lib env (uok_x lib (fragX_n0 (by decide)))
      (fun s hs gul tm r => mink_pure (codeOK_none lib) rfl ((CallTreeA.n0 3).annot P) hs gul tm r) rfl)
    (sixN_of_uok lib env (uok_x lib (FragX.frag (nm := Nomm.n1 (A 0)) fun _ => trivial))
      (fun s hs gul tm r => mink_pure (codeOK_none lib) rfl ((CallTreeA.n1 (A 0)).annot P) hs gul tm r) rfl)
    (by decide)

/-- **`[4 [6 [2 [0 3] [0 2]] [0 3] [1 0]]]` meets both halves of the
contract**: a `%6` with a calling test under `%next`, the operand of `%4`. -/
theorem fourSixCall_contract (lib : Lib) (env : CallEnv) {c : Straight Map}
    (hc : finishLUC (S := S) (Map := Map) env
      (Nomm.n4 (Nomm.n6 (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none) (Nomm.n0 3) (Nomm.n1 (A 0)))) = some c)
    (N : Needs) : c.need = NeedOrd.this ∧ ∀ s,
      ContractFwd lib N s (n2 (A 4) (n4 (A 6) (n3 (A 2) (slot 3) (slot 2)) (slot 3) (quote (A 0)))) [s] c ∧
      ContractBwd lib N s (n2 (A 4) (n4 (A 6) (n3 (A 2) (slot 3) (slot 2)) (slot 3) (quote (A 0)))) [s] c :=
  have H := finishLUC_contractGBW (S := S) (Map := Map) lib (P := fun _ => True) N
    (fun hr => four_doneT lib (six2N_runTE lib env _) (minkC4_four lib _ _) (by decide) (by simp [gen0]) rfl
      upBelow_gen0 clear_gen0 condBelow_gen0 hr) hc
  ⟨H.1, fun s => H.2 s trivial⟩

-- The code of `fourSixCall_contract`'s nomm exists and agrees with `+mink`.
#guard SixCheck.sem [Nomm.n4 (Nomm.n6 (Nomm.n2 (Nomm.n0 3) (Nomm.n0 2) Option.none) (Nomm.n0 3) (Nomm.n1 (A 0)))] ==
  (1, 1, 24, 24)

-- The whole-subject code of both nomms exists and agrees with `+mink` on
-- the 24 subjects of `CompSixLSCheck.lean`.
#guard SixCheck.sem [Nomm.n4 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n0 3) (Nomm.n1 (A 0))),
  Nomm.n3 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n0 3) (Nomm.n1 (A 0)))] == (2, 2, 48, 48)

end Comp
end SkaModel
end Formalization
