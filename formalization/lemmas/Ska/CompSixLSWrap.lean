import lemmas.Ska.CompSixLSDone

/-!
# `[6 c a b]` under `%done` with a calling test: the wrapped fork

README Gaps 12.34, step 2.  With a calling test (`hinted` true) `+past-fork`
puts each branch's need into a bond at the fork's own label, `[yes [bunt ~
[yes need]~]]`, so the labels of `entries` repeat and `RunOKGB.nodup` is
false (`CompSixLSCheck.lean`, `doneTally`).  The labels of the entries that
ask something stay distinct (checked on the 147 runs with a calling test:
`relaxTally` in the scratch check of this session, 0 of 147 repeat; the 294
entries that repeat a label are the wrappers, whose sure need is `bunt`).

The repeated label costs nothing at the top: the gate of `+kern` does
nothing at a `bunt` sure need (`sureRequireLook` of `bunt` is `none`), so
`+kern` walks the wrapped need exactly as the unwrapped one (`WalkEq`,
`kern_walkEq`, `kerf_walkEq`).  So the relation of the result is stated on
the UNWRAPPED need, whose labels are distinct: `SixDW` gives a `nexU` with
the run's jump, `WalkEq` of the run's need and `nexU`'s, and `RunOKGB` of
`nexU`; the top (`finishLUC_contractGBW`) reads `+kerf` of the run's result
as `+kerf` of `nexU`.

* `WalkEq`, `walkEq_refl`, `walkLazy_wrap`, `walkForks_last`, `walkEq_six`.
* `kernGate_bunt`, `kern_walkEq`, `kerf_walkEq`.
* `SixDW`, `SixD.toW`, `finishLUC_contractGBW`, `finishLUC_contractSixDW`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Walks that do nothing at a `bunt` need -/

/-- **Two needs that every walk which does nothing at a `bunt` sure need
walks alike.** -/
def WalkEq (l l' : Lazy S) : Prop :=
  ∀ (f : Nat → Sure S → CM Map Unit), (∀ (o : Nat) (g : Gen Map), f o Sure.bunt g = some ((), g)) →
    ∀ o, walkLazy f o l = walkLazy f o l'

theorem walkEq_refl (l : Lazy S) : WalkEq (Map := Map) l l := fun _ _ _ => rfl

/-- **The wrapper of `+past-fork` is walked as the need it wraps.** -/
theorem walkLazy_wrap {f : Nat → Sure S → CM Map Unit} (hf : ∀ (o : Nat) (g : Gen Map), f o Sure.bunt g = some ((), g))
    (y : Nat) (a : Lazy S) : walkLazy f y (mk Sure.bunt [] [(y, a)]) = walkLazy f y a := by
  funext g
  simp only [walkLazy, walkForks, walkBonds, bind_apply, hf, Option.bind_some, List.isEmpty_nil,
    List.isEmpty_cons, Bool.true_and, Bool.false_eq_true, if_false, pure_apply]
  cases walkLazy f y a g with
  | none => rfl
  | some p => rfl

/-- The last fork of a list, walked alike. -/
theorem walkForks_last {f : Nat → Sure S → CM Map Unit} {y n : Nat} {a a' b b' : Lazy S}
    (ha : walkLazy f y a = walkLazy f y a') (hb : walkLazy f n b = walkLazy f n b') :
    ∀ F : List ((Nat × Lazy S) × (Nat × Lazy S)),
      walkForks f (F ++ [((y, a), (n, b))]) = walkForks f (F ++ [((y, a'), (n, b'))])
  | [] => by simp only [List.nil_append, walkForks, ha, hb]
  | ((oy, u), (on, v)) :: rest => by
    simp only [List.cons_append, walkForks, walkForks_last ha hb rest]

/-- **The need of a `%6` with the wrapped fork and with the plain one.** -/
theorem walkEq_six (s : Sure S) (F : List ((Nat × Lazy S) × (Nat × Lazy S))) (B : List (Nat × Lazy S))
    {y n : Nat} {a a' b b' : Lazy S}
    (ha : ∀ (f : Nat → Sure S → CM Map Unit), (∀ (o : Nat) (g : Gen Map), f o Sure.bunt g = some ((), g)) →
      walkLazy f y a = walkLazy f y a')
    (hb : ∀ (f : Nat → Sure S → CM Map Unit), (∀ (o : Nat) (g : Gen Map), f o Sure.bunt g = some ((), g)) →
      walkLazy f n b = walkLazy f n b') :
    WalkEq (Map := Map) (mk s (F ++ [((y, a), (n, b))]) B) (mk s (F ++ [((y, a'), (n, b'))]) B) := by
  intro f hf o
  have e1 : (F ++ [((y, a), (n, b))]).isEmpty = false := by simp
  have e2 : (F ++ [((y, a'), (n, b'))]).isEmpty = false := by simp
  simp only [walkLazy, e1, e2, Bool.false_and, Bool.false_eq_true, if_false]
  rw [walkForks_last (ha f hf) (hb f hf) F]

/-! ## `+kern` and `+kerf` -/

theorem toList_empty : HoonSet.toList (HoonSet.empty : S) = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun x => HoonSet.mem_empty x

/-- `+sure-require-look` of `bunt` is `none`. -/
theorem sureRequireLook_bunt (g : Gen Map) :
    (sureRequireLook (Sure.bunt : Sure S) : CM Map Need) g = some (Need.none, g) := by
  simp only [sureRequireLook, Sure.bunt, toList_empty, List.foldl_nil, pure_apply]

/-- **`+kern` walks the wrapped need as the plain one.** -/
theorem kern_walkEq {l l' : Lazy S} (hW : WalkEq (Map := Map) l l') (o : Nat) :
    (kern o l : CM Map Nat) = kern o l' := by
  funext g
  simp only [kern, bind_apply, re_apply, Option.bind_some, get_apply]
  split
  · rfl
  · rw [hW _ (fun o' g' => by
      simp only [bind_apply, sureRequireLook_bunt, Option.bind_some, if_true, ↓reduceIte, pure_apply]) o]

/-- **`+kerf` of two results with one jump and needs walked alike.** -/
theorem kerf_walkEq {nex nex' : NextL S} (hth : nex.th = nex'.th) (hW : WalkEq (Map := Map) nex.laz nex'.laz) :
    (kerf nex : CM Map (Nat × Nat)) = kerf nex' := by
  unfold kerf
  rw [hth]
  simp only [kern_walkEq hW]

/-! ## The relation and the top -/

/-- **`SixD` read on the unwrapped need**: every run under `%done` returns a
result `nex` (at most `k` entries) and there is a `nexU` with its jump,
walked alike, that meets `RunOKGB`. -/
abbrev SixDW (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) (k : Nat) : Prop :=
  ∀ {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    runLC env sup nm (CGoalL.done : CGoalL S) region g0 = some (nex, g1) →
    (∃ nexU : NextL S, nexU.th = nex.th ∧ WalkEq (Map := Map) nex.laz nexU.laz ∧
      RunOKGB lib N P f (CGoal.done : CGoal S) g0 g1 nexU) ∧ (entries nex.laz).length ≤ k

theorem SixD.toW {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm} {k : Nat}
    (H : SixD (S := S) (Map := Map) lib N env P f nm k) : SixDW (S := S) (Map := Map) lib N env P f nm k :=
  fun b0 d0 hu hcl hcb hr =>
    ⟨⟨_, rfl, walkEq_refl _, (H b0 d0 hu hcl hcb hr).1⟩, (H b0 d0 hu hcl hcb hr).2⟩

/-- **The contract from `RunOKGB` of an unwrapped result** (`contractGBQ`
with `+kerf` of the run's result read as `+kerf` of `nexU`). -/
theorem finishLUC_contractGBW (lib : Lib) {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm} (N : Needs)
    (hR : ∀ {nex : NextL S} {gE : Gen Map}, runLC env Option.none nm (CGoalL.done : CGoalL S) [] (gen0 : Gen Map) =
      some (nex, gE) → ∃ nexU : NextL S, nexU.th = nex.th ∧ WalkEq (Map := Map) nex.laz nexU.laz ∧
        RunOKGB lib N P f (CGoal.done : CGoal S) gen0 gE nexU)
    {c : Straight Map} (h : finishLUC (S := S) env nm = some c) :
    c.need = NeedOrd.this ∧ ∀ s, P s → ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c := by
  unfold finishLUC at h
  obtain ⟨⟨nex0, gE⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o', sub⟩, g8⟩, hk, hts⟩ := Option.bind_eq_some_iff.mp h
  simp only at hts
  obtain ⟨nex, hth, hW, R⟩ := hR hr
  rw [kerf_walkEq hth.symm hW] at hk
  exact contractGBQ lib N R hk hts

/-- **The contract from `SixDW`.** -/
theorem finishLUC_contractSixDW (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    {k : Nat} (H : SixDW (S := S) (Map := Map) lib N env P f nm k) {c : Straight Map}
    (hc : finishLUC (S := S) env nm = some c) :
    c.need = NeedOrd.this ∧ ∀ s, P s → ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c :=
  finishLUC_contractGBW lib N (fun hr => (H (by simp [gen0]) rfl upBelow_gen0 clear_gen0 condBelow_gen0 hr).1) hc

/-! ## The run with any test -/

theorem entries_wrap (y : Nat) (a : Lazy S) : entries (mk (Sure.bunt : Sure S) [] [(y, a)]) = (y, a) :: entries a := by
  simp [entries, bondEntries, forkEntries]

/-- **`[6 c a b]` under `%done` or `%pick z o` taken apart, with any
test** (the one `| _` branch of the run's `%6`; the branches run under the
same goal): `+past-fork` leaves the fork (`hinted` false) or wraps each
branch's need in a bond at its label (`hinted` true); the end is `+copy` of
the test with the fork, or, past `+lazy-max`, `+lazy-shut` behind the test
and then `+copy`. -/
theorem runLC_six_done_apartW (env : CallEnv) (sup : Option Nomm) {c a b : Nomm}
    {region : List Nat} {g0 g4 : Gen Map} {nex : NextL S} {goal : CGoalL S}
    (hg : goal = CGoalL.done ∨ ∃ z o, goal = CGoalL.pick z o)
    (h : runLC env sup (Nomm.n6 c a b) goal region g0 = some (nex, g4)) :
    ∃ (x1 x0 xc : NextL S) (g1 g2 g3 : Gen Map) (l0 l1 : Lazy S),
      runLC env sup b goal region g0 = some (x1, g1) ∧ runLC env sup a goal region g1 = some (x0, g2) ∧
      x0.th.args = [] ∧ x1.th.args = [] ∧
      runLC env sup c (CGoalL.pick (jmp0 g2.bo) (jmp0 (g2.bo + 1))) region (sixGenL g2 x0.th x1.th region) =
        some (xc, g3) ∧
      ((l0 = x0.laz ∧ l1 = x1.laz) ∨
        (l0 = mk (Sure.bunt : Sure S) [] [(g2.bo, x0.laz)] ∧ l1 = mk (Sure.bunt : Sure S) [] [(g2.bo + 1, x1.laz)])) ∧
      (if !(lazyBig (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] [])) then
          copyL xc (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] [])
        else (do
          let o ← emit ⟨[], [], Termin.hop xc.th⟩
          let lazy ← lazyShut o (mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] [])
          copyL ⟨xc.laz, jmp0 o⟩ lazy : CM Map (NextL S))) g3 = some (nex, g4) := by
  rcases hg with rfl | ⟨z, o, rfl⟩
  all_goals
    simp only [runLC, runLCG, runLCX] at h
    obtain ⟨x1, g1, h1, h⟩ := bind_some h
    obtain ⟨x0, g2, h2, h⟩ := bind_some h
    simp only [bind_apply, emit_apply, setTag_apply, Option.bind_some] at h
    by_cases a0' : x0.th.args ≠ []
    · simp [a0'] at h
    have a0 : x0.th.args = [] := by simpa using a0'
    by_cases a1' : x1.th.args ≠ []
    · simp [a0, a1'] at h
    have a1 : x1.th.args = [] := by simpa using a1'
    simp only [a0, a1, ne_eq, not_true_eq_false, if_false] at h
    obtain ⟨lz, gl, hl, h⟩ := bind_some h
    simp only [liftO] at hl
    obtain ⟨lz', hpf, e⟩ := Option.map_eq_some_iff.mp hl
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨xc, g3, h3, h⟩ := bind_some h
    have hlz : ∃ l0 l1, lz' = mk (Sure.bunt : Sure S) [((g2.bo, l0), (g2.bo + 1, l1))] [] ∧
        ((l0 = x0.laz ∧ l1 = x1.laz) ∨
          (l0 = mk (Sure.bunt : Sure S) [] [(g2.bo, x0.laz)] ∧ l1 = mk (Sure.bunt : Sure S) [] [(g2.bo + 1, x1.laz)])) := by
      unfold pastFork at hpf
      split at hpf
      · cases hpf
      · simp only [Option.some.injEq] at hpf
        subst hpf
        exact ⟨_, _, by simp only [emitted_bo], Or.inl ⟨rfl, rfl⟩⟩
      · simp only [Option.some.injEq] at hpf
        subst hpf
        exact ⟨_, _, by simp [fork_mk, sure_mk, bond_mk, emitted_bo], Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨l0, l1, rfl, hl01⟩ := hlz
    refine ⟨x1, x0, xc, g1, g2, g3, l0, l1, h1, h2, a0, a1, h3, hl01, ?_⟩
    rw [softLess_noSoft] at h
    exact h

/-- **The end of a `%6` run when the fork is small**: `+copy` of the test
with the fork. -/
theorem sixTail_small {xc : NextL S} {lw : Lazy S} {g3 g4 : Gen Map} {nex : NextL S}
    (h : (if !(lazyBig lw) then copyL xc lw else (do
          let o ← emit ⟨[], [], Termin.hop xc.th⟩
          let lazy ← lazyShut o lw
          copyL ⟨xc.laz, jmp0 o⟩ lazy : CM Map (NextL S))) g3 = some (nex, g4))
    (hb : lazyBig lw = false) : copyL xc lw g3 = some (nex, g4) := by
  rw [hb] at h
  simpa only [Bool.not_false, ↓reduceIte] using h

/-- **`[6 c a b]` under `%done` with any test of `PickD` and branches of
`SixDW`** (`six_doneQ` on the unwrapped need): the test may call, so
`+past-fork` may wrap each branch's need in a bond at the fork's own label;
the relation is stated for `nexU`, the result with the plain fork of the
branches' unwrapped needs, which `+kern` walks as the real one
(`walkEq_six`, `walkLazy_wrap`).  Branches of `SixDW` may be `%6` again. -/
theorem six_doneGBW (lib : Lib) {N : Needs} (env : CallEnv) {P : Noun → Prop} {fc fa fb : Noun} {c a b : Nomm}
    {kc ka kb : Nat} (Hc : PickD (S := S) (Map := Map) lib N env P fc c kc)
    (Ha : SixDW (S := S) (Map := Map) lib N env P fa a ka) (Hb : SixDW (S := S) (Map := Map) lib N env P fb b kb)
    (hk : ka + kb + 5 ≤ lazyMax) :
    SixDW (S := S) (Map := Map) lib N env P (n4 (A 6) fc fa fb) (Nomm.n6 c a b) (kc + ka + kb + 4) := by
  intro sup region g0 g4 nex b0 d0 hu hcl0 hcb0 h
  obtain ⟨x1, x0, xc, g1, g2, g3, l0, l1, h1, h2, hx0a, hx1a, h3, hl01, hrest⟩ := runLC_six_done_apartW env sup (Or.inl rfl) h
  obtain ⟨⟨x1U, h1th, W1, Rb⟩, sb⟩ := Hb b0 d0 hu hcl0 hcb0 h1
  obtain ⟨⟨x0U, h0th, W0, Ra⟩, sa⟩ := Ha (Nat.le_trans b0 Rb.ext.2.1) (Rb.ext.2.2.1.trans d0) (Rb.grow.up hu)
    (hcl0.growU Rb.grow) (Rb.cfr.below hcb0) h2
  have e0 : (entries l0).length ≤ ka + 1 := by
    rcases hl01 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · omega
    · rw [entries_wrap]; simp only [List.length_cons]; omega
  have e1 : (entries l1).length ≤ kb + 1 := by
    rcases hl01 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · omega
    · rw [entries_wrap]; simp only [List.length_cons]; omega
  obtain ⟨rfl, hn, -, R⟩ := six_doneQ lib b0 d0 hu hcl0 hcb0 hx0a hx1a Rb h1th Ra h0th
    (fun a b c d e f => Hc (jmp0 g2.bo) (jmp0 (g2.bo + 1)) rfl rfl a b c d e f h3) e0 e1 (by omega)
    (sixTail_small hrest)
  refine ⟨⟨_, ?_, ?_, R⟩, by omega⟩
  · rfl
  refine walkEq_six _ xc.laz.fork xc.laz.bond (fun f hf => ?_) (fun f hf => ?_)
  · rcases hl01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact W0 f hf g2.bo
    · exact (walkLazy_wrap hf g2.bo x0.laz).trans (W0 f hf g2.bo)
  · rcases hl01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact W1 f hf (g2.bo + 1)
    · exact (walkLazy_wrap hf (g2.bo + 1) x1.laz).trans (W1 f hf (g2.bo + 1))

end Comp
end SkaModel
end Formalization
