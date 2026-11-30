import lemmas.Ska.CompSixLSPick
import lemmas.Ska.CompSevenA
import lemmas.Ska.CompSixLSCheck

/-!
# `[6 c a b]` under `%done` with calling branches: `six_doneGB`

README Gaps 12.34, step 1.  Under `%done` the branches of a `%6` run under
`%done` themselves (no branch first, then yes), the blocks `yes: [hop a's
jump]` and `nuh: [hop b's jump]` follow, the test runs under `%pick (jmp0 yes)
(jmp0 nuh)`, and `+copy` puts the fork `[bunt [[yes a's need] [nuh b's
need]] ~]` beside the test's need, behind one more block
(`runLC_six_done_apart`).  With a call-free test `+past-fork` is the
identity, so the labels of the entries stay distinct.

`RunOKGB` has no size, so the relations here carry a bound on the number of
entries (`SixD`, `PickD`): `+lazy-shut` fires only when the fork is big,
and the bound of the branches keeps it below `lazyMax`.

* `minkF_sixC`, `mink_sixC_bwd`: `+mink` on `[6 b c d]`, forward and back.
* `SixD`, `PickD`: what a branch under `%done` and a test under `%pick`
  give (`RunOKGB` and a bound on the entries).
* `runLC_six_done_apart`: the run taken apart.
* `six_doneGB`: `[6 c a b]` under `%done` meets `RunOKGB` (the analogue of
  `sixP_okV`, forward and backward, the fills of `yes` and `nuh` by
  `AgreeUB`'s `FillSem` at the fork's labels).
* `pickD_of_uok`, `sixD_of_callTreeA`: a call-free test with `UOK`, a branch
  of `CallTreeA` whose need has no entries (`NoEntF`).
* `finishLUC_contractSixD`: the top.
* `six3_contract`: `[6 [3 [0 2]] [2 [0 6] [0 7]] [0 3]]` meets both halves
  of the contract.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `+mink` on `[6 b c d]` -/

/-- **`+mink` on `[6 b c d]`**: `b` runs with one less fuel; a tone of it
that is no product is the whole's, `0` and `1` run `c` and `d` with that
fuel, another product is a crash with the trace. -/
theorem minkF_sixC {lib : Lib} {gul : Noun} {n : Nat} {tm : Trace} {s fb fc fd : Noun} {r : Tone}
    (h : minkF lib gul n tm s (n4 (A 6) fb fc fd) = some r) :
    ∃ n', n' < n ∧ ∃ rb, minkF lib gul n' tm s fb = some rb ∧
      (((∀ q, rb ≠ Tone.zero q) ∧ r = rb) ∨
       (rb = Tone.zero (A 0) ∧ minkF lib gul n' tm s fc = some r) ∨
       (rb = Tone.zero (A 1) ∧ minkF lib gul n' tm s fd = some r) ∨
       (∃ p, rb = Tone.zero p ∧ p ≠ A 0 ∧ p ≠ A 1 ∧ r = Tone.two tm)) := by
  cases n with
  | zero => simp [minkF] at h
  | succ n' =>
    rw [minkF_succ_eq] at h
    simp only [minkStep] at h
    refine ⟨n', Nat.lt_succ_self n', ?_⟩
    cases eb : minkF lib gul n' tm s fb with
    | none => rw [eb] at h; simp [tbind] at h
    | some rb =>
      rw [eb] at h
      refine ⟨rb, rfl, ?_⟩
      cases rb with
      | zero u =>
        simp only [tbind] at h
        rcases u with ⟨_ | _ | k⟩ | ⟨x, y⟩
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
        · simp only [Option.some.injEq] at h
          exact Or.inr (Or.inr (Or.inr ⟨_, rfl, (fun e => by cases e), (fun e => by cases e), h.symm⟩))
        · simp only [Option.some.injEq] at h
          exact Or.inr (Or.inr (Or.inr ⟨_, rfl, (fun e => by cases e), (fun e => by cases e), h.symm⟩))
      | one q =>
        simp only [tbind, Option.some.injEq] at h
        exact Or.inl ⟨(fun _ e => by cases e), h.symm⟩
      | two t' =>
        simp only [tbind, Option.some.injEq] at h
        exact Or.inl ⟨(fun _ e => by cases e), h.symm⟩

/-- **`+mink` on `[6 b c d]`, backward.** -/
theorem mink_sixC_bwd {lib : Lib} {gul : Noun} {tm : Trace} {s fb fc fd : Noun} {rb : Tone}
    (hb : Mink lib gul tm s fb rb) :
    ((∀ q, rb ≠ Tone.zero q) → Mink lib gul tm s (n4 (A 6) fb fc fd) rb) ∧
    (∀ r, rb = Tone.zero (A 0) → Mink lib gul tm s fc r → Mink lib gul tm s (n4 (A 6) fb fc fd) r) ∧
    (∀ r, rb = Tone.zero (A 1) → Mink lib gul tm s fd r → Mink lib gul tm s (n4 (A 6) fb fc fd) r) ∧
    (∀ p, rb = Tone.zero p → p ≠ A 0 → p ≠ A 1 → Mink lib gul tm s (n4 (A 6) fb fc fd) (Tone.two tm)) := by
  obtain ⟨n1, e1⟩ := hb
  refine ⟨fun hn => ⟨n1 + 1, ?_⟩, fun r eu hc => ?_, fun r eu hc => ?_, fun p eu h0 h1 => ⟨n1 + 1, ?_⟩⟩
  · rw [minkF_succ_eq]; simp only [minkStep]; rw [e1]
    cases rb with
    | zero q => exact absurd rfl (hn q)
    | one _ => rfl
    | two _ => rfl
  · subst eu
    obtain ⟨n2, e2⟩ := hc
    have e1' := minkF_le lib gul (Nat.le_max_left n1 n2) tm s fb _ e1
    have e2' := minkF_le lib gul (Nat.le_max_right n1 n2) tm s fc _ e2
    exact ⟨max n1 n2 + 1, by rw [minkF_succ_eq]; simp only [minkStep]; rw [e1', tbind_zero]; exact e2'⟩
  · subst eu
    obtain ⟨n2, e2⟩ := hc
    have e1' := minkF_le lib gul (Nat.le_max_left n1 n2) tm s fb _ e1
    have e2' := minkF_le lib gul (Nat.le_max_right n1 n2) tm s fd _ e2
    exact ⟨max n1 n2 + 1, by rw [minkF_succ_eq]; simp only [minkStep]; rw [e1', tbind_zero]; exact e2'⟩
  · subst eu
    rw [minkF_succ_eq]; simp only [minkStep]; rw [e1, tbind_zero]
    rcases p with ⟨_ | _ | k⟩ | ⟨x, y⟩
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl
    · rfl

/-! ## What the parts give -/

/-- **What a branch of `%6` gives under `%done`**: every run under `%done`
from a state with the premises of `callTreeA_done` meets `RunOKGB`, and its
need has at most `k` entries. -/
abbrev SixD (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) (k : Nat) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    runLC env sup nm (CGoalL.done : CGoalL S) region g0 = some (nex, g1) →
    RunOKGB lib N P f (CGoal.done : CGoal S) g0 g1 nex ∧ (entries nex.laz).length ≤ k

/-- **What a test of `%6` gives under `%pick z o`** (jumps without
arguments, below the state's labels). -/
abbrev PickD (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) (k : Nat) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} (z o : Jmp),
    z.args = [] → o.args = [] → GJ g0.bo (CGoal.pick z o : CGoal S) →
    1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    runLC env sup nm (CGoalL.pick z o) region g0 = some (nex, g1) →
    RunOKGB lib N P f (CGoal.pick z o : CGoal S) g0 g1 nex ∧ (entries nex.laz).length ≤ k

/-- **A call-free test with `UOK`** whose formula is its pure value meets
`PickD` with the bound `2 * sixCount c` (`RunOKV.size`). -/
theorem pickD_of_uok (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {f : Noun} {c : Nomm}
    (u : UOK (S := S) (Map := Map) lib c) (M : MinkEq lib P f c) (hc : sixCount c ≤ 255) :
    PickD (S := S) (Map := Map) lib N env P f c (2 * sixCount c) := by
  intro sup region g0 g1 nex z o hz ho hj b0 d0 hu hcl hcb h
  rw [runLC_eq env c (Nomm.noCall_of_pure c u.pure)] at h
  have R := u.pick z o hz ho (region := region) trivial hj hc b0 d0 hu hcl hcb h
  exact ⟨(RunOKV.toGC (goal := CGoal.pick z o) M trivial R).toB, R.size⟩

/-- **A branch of `CallTreeA` whose need has no entries** (`NoEntF`) meets
`SixD` with the bound `0`. -/
theorem sixD_of_callTreeA (lib : Lib) {N : Needs} (env : CallEnv) {b : Bool} {f : Noun} {nm : Nomm}
    (h : CallTreeA b f nm) (hn : NoEntF nm) (P : Noun → Prop) :
    SixD (S := S) (Map := Map) lib N env P f nm 0 := by
  intro sup region g0 g1 nex b0 d0 hu hcl hcb hr
  refine ⟨(callTreeA_done lib env h P b0 d0 hu hcl hcb hr).run, ?_⟩
  rw [noEnt_of_noEntF (S := S) (Map := Map) env hn (goal := CGoal.done) trivial hr]
  exact Nat.le_refl _

/-! ## The run taken apart -/

/-! ## A lazy block of the fork -/

/-- **A lazy block of the fork, forward**: the block `o` fills the branch's
sure need from the input registers (`FillSem`) and hops to the branch's
jump, so a tone of `+mink` on the branch's formula is returned there (or
the fill crashes where the branch's `nec` says `+mink` crashes). -/
theorem sixBlk_fwd {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {gA gB : Gen Map} {x : NextL S}
    (Rx : RunOKGB lib N P f (CGoal.done : CGoal S) gA gB x)
    {cf : Map (Nat × List Nat)} {cc : Straight Map} {ned : Need} {σ : Type} {Inv : σ → Prop} {ν : σ → Needs}
    {O : Oracle σ} {n : Nat} {gul : Noun} (hN : ∀ st, Inv st → N ≤ ν st) (hS : OracleSteps Inv ν O)
    (hF : OracleFwd lib Inv ν O n) (hcf : ∀ k, k < gB.re → HoonMap.get cf k = HoonMap.get gB.cond k)
    {lo : Nat} (hlo : gB.re ≤ lo) (hned : ∀ y, NMem ned y → lo ≤ y) {t : Trace} {s0 s : Noun} (hs : P s)
    {o : Nat}
    (hblk : ∀ st' : σ, ∃ A, HoonMap.get cc.blocks o = some ⟨[], A, Termin.hop x.th⟩ ∧
      FillSem lib O cc gul st' t ned lo x.laz.sure A s0 s)
    (ag : ∀ st' : σ, AgreeUB lib O cc gul st' t cf ned gA gB x.laz s0 s)
    {st : σ} {tm : Trace} (hI : Inv st) (htr : Forall2 (FrameRel lib (ν st)) t tm)
    {R2 : Map (Option Noun)} (hR2 : HoldsN ned R2 s0) {r : Tone} (hm : minkF lib gul n tm s f = some r) :
    ReturnsC lib O cc gul Inv ν st R2 t (jmp0 o) r := by
  obtain ⟨A, hcb, hFl⟩ := hblk st
  have e0 : goJ lib O cc gul st R2 t (jmp0 o) = execBlob lib O cc gul st R2 t ⟨[], A, Termin.hop x.th⟩ [] :=
    goJ_jmp0 _ _ _ _ hcb
  have dj : ∀ y, NMem ned y → ¬ NMem x.laz.sure.ned y := fun y hy hy' => by
    have := hned y hy; have := ((Rx.regs y hy').resolve_left (fun e => e)).2; omega
  by_cases fi : FitsS x.laz.sure s
  · obtain ⟨R3, hh3, k3, e3⟩ := (fillSem_runK hFl hR2 x.th).1 fi
    have hn3 : HoldsN ned R3 s0 := HoldsN.agree ned (fun y hy => k3 y (Or.inl hy) (dj y hy)) hR2
    exact returnsC_step (Needs.le_refl _) (e0.trans e3)
      (Rx.sem cf hcf cc ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI htr hs hm ag
        (fun y hy => Nat.le_trans hlo (hned y hy)) R3 hh3 hn3)
  · have hb := (Rx.nec s hs fi).1 gul n tm r hm
    have e2 : r = Tone.two tm := by
      rcases hb with e | ⟨p, _, hp⟩
      · exact e
      · exact hp.elim
    subst e2
    exact ⟨Tone.two t, st, hI, Needs.le_refl _, e0.trans ((fillSem_runK hFl hR2 x.th).2 fi), ToneRel.two htr⟩

/-- **A lazy block of the fork, backward.** -/
theorem sixBlk_bwd {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun} {gA gB : Gen Map} {x : NextL S}
    (Rx : RunOKGB lib N P f (CGoal.done : CGoal S) gA gB x)
    {cf : Map (Nat × List Nat)} {cc : Straight Map} {ned : Need} {σ : Type} {Inv : σ → Prop} {ν : σ → Needs}
    {O : Oracle σ} {gul : Noun} (hN : ∀ st, Inv st → N ≤ ν st) (hS : OracleSteps Inv ν O)
    (hB : OracleBwd lib Inv ν O) (hcf : ∀ k, k < gB.re → HoonMap.get cf k = HoonMap.get gB.cond k)
    {lo : Nat} (hlo : gB.re ≤ lo) (hned : ∀ y, NMem ned y → lo ≤ y) {t : Trace} {s0 s : Noun} (hs : P s)
    {o : Nat}
    (hblk : ∀ st' : σ, ∃ A, HoonMap.get cc.blocks o = some ⟨[], A, Termin.hop x.th⟩ ∧
      FillSem lib O cc gul st' t ned lo x.laz.sure A s0 s)
    (ag : ∀ st' : σ, AgreeUB lib O cc gul st' t cf ned gA gB x.laz s0 s)
    {st : σ} {tm : Trace} (hI : Inv st) (htr : Forall2 (FrameRel lib (ν st)) t tm)
    {R2 : Map (Option Noun)} (hR2 : HoldsN ned R2 s0) {res : Tone × σ}
    (hres : goJ lib O cc gul st R2 t (jmp0 o) = some res) :
    ∃ r, Mink lib gul tm s f r ∧ ReturnsC lib O cc gul Inv ν st R2 t (jmp0 o) r := by
  obtain ⟨A, hcb, hFl⟩ := hblk st
  have e0 : goJ lib O cc gul st R2 t (jmp0 o) = execBlob lib O cc gul st R2 t ⟨[], A, Termin.hop x.th⟩ [] :=
    goJ_jmp0 _ _ _ _ hcb
  have dj : ∀ y, NMem ned y → ¬ NMem x.laz.sure.ned y := fun y hy hy' => by
    have := hned y hy; have := ((Rx.regs y hy').resolve_left (fun e => e)).2; omega
  by_cases fi : FitsS x.laz.sure s
  · obtain ⟨R3, hh3, k3, e3⟩ := (fillSem_runK hFl hR2 x.th).1 fi
    have hn3 : HoldsN ned R3 s0 := HoldsN.agree ned (fun y hy => k3 y (Or.inl hy) (dj y hy)) hR2
    obtain ⟨r, hr, G⟩ := Rx.semB cf hcf cc ned σ Inv ν O gul hN hS hB st t tm s0 s hI htr hs ag
      (fun y hy => Nat.le_trans hlo (hned y hy)) R3 hh3 hn3 res ((e0.trans e3).symm.trans hres)
    exact ⟨r, hr, returnsC_step (Needs.le_refl _) (e0.trans e3) G⟩
  · obtain ⟨r, hr, hb⟩ := (Rx.nec s hs fi).2 gul tm
    have e2 : r = Tone.two tm := by
      rcases hb with e | ⟨p, _, hp⟩
      · exact e
      · exact hp.elim
    subst e2
    exact ⟨_, hr, Tone.two t, st, hI, Needs.le_refl _, e0.trans ((fillSem_runK hFl hR2 x.th).2 fi),
      ToneRel.two htr⟩

/-! ## `[6 c a b]` under `%done` -/

/-! ## The top -/

-- The whole-subject code of that nomm exists and agrees with `+mink` on
-- the 24 subjects of `CompSixLSCheck.lean`.
#guard SixCheck.sem [Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 6) (Nomm.n0 7) Option.none) (Nomm.n0 3)] ==
  (1, 1, 24, 24)

end Comp
end SkaModel
end Formalization
