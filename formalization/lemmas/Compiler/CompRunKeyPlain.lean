import lemmas.Compiler.CompRunDirectRingM
import lemmas.Compiler.CompRunDirectRingN
import lemmas.Ska.CompRingRunEq

/-!
# The memo-keyed direct call in the plain classes (track K, README Gaps 19 (h))

The plain classes (`CompRunRClass`, `CompRunTClass`, `CompRunTNClass`) link `runLCM`.  The
direct call at a memo key (`~+` with a constant safe hint: `%cam` / `%csm`) is linked through
a ring only (`comp_run_n2_directXTTG`, `comp_run_n2_directNTTG`, against `runLCMR`, at any
key).  Where no direct callee has a ring (`RingFreeN`), `runLCMR` is `runLCM` (`runLCMR_eq`),
so the ring link at `rin = ~` is the plain one, at every key.

* `yOk_eq` (moved from `CompRunTClass.lean`): equality is a `YOk`.
* `runLCMR_fn_eq`, `crxt_congr`, `resForR_congr`: a link and a result read the run at their
  nomm only, so they move between `runLCMR` and `runLCM` under `RingFreeN`.
* `res_n2_callMR`, `res_n2_dropMR`, **`res_n2_directMR`**: what the direct call at any key
  returns under `mono` `&` against any run `R` whose case `%2` on the call is `callDMR`
  (`CaseDMR`: `runLCMR env true msup`, or the hinted `runLCH` with no ring; the `mono` `|` ones are
  `res_n2_callNR` .. in `CompRunDirectRingN.lean`).
* **`partRT_n2_key`**, **`partRTN_n2_key`**: the direct call at any key as a threaded part of
  the plain class at `mono` `&` / `|`, from threaded parts `p`, `q`, no ring, `memoNeed`, and
  `CallNounMT` at the key.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-! ## Moving a link between `runLCMR` and `runLCM` -/

/-- **`runLCMR` is `runLCM` at a ring-free nomm**, as functions of the goal and the region. -/
theorem runLCMR_fn_eq (env : CallEnv) (mono : Bool) {n : Nomm} (h : RingFreeN env n) (msup : Option Nomm) :
    (runLCMR env mono msup n : CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) = runLCM env mono msup n :=
  funext fun goal => funext fun region => runLCMR_eq env mono n h msup goal region

/-- A threaded link reads its run at its nomm only. -/
theorem crxt_congr {R R' : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {n : Nomm} {goal : CGoalL CSet}
    {region : List Nat} {g : Gen (TreapMap mugF)} (h : CompRunAtXT R ctx X Y n goal region g) (e : R n = R' n) :
    CompRunAtXT R' ctx X Y n goal region g := by
  intro x mono sup hx hX
  rw [← e]
  exact h x mono sup hx hX

/-- What a run returns reads the run at its nomm only. -/
theorem resForR_congr {R R' : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)} {n : Nomm}
    {region : List Nat} (h : ResForR R n region) (e : R n = R' n) : ResForR R' n region := by
  intro goal g g' nex hi h'
  rw [← e] at h'
  exact h goal g g' nex hi h'

/-- **Equality is a `YOk`**: the case with no miss. -/
theorem yOk_eq (X : GenRest → Noun → Noun → Prop) : YOk X (· = ·) :=
  ⟨fun _ => rfl, fun h1 h2 => h1.trans h2, fun hx h => h ▸ hx, fun hX h => h ▸ hX⟩

/-! ## What the direct call at a memo key returns under `mono` `&` -/

/-- **What the call at `mono` `&` through a ring returns**, at any memo key, not dropped, on
every goal with `GInv`, against any run `R` with `CaseDMR`: a register of the result is one of the
goal's or at or above the counter. -/
theorem res_n2_callMR {env : CallEnv} {R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)} {p q : Nomm} {region : List Nat}
    (ihp : ResForR R p region) (ihq : ResForR R q region)
    {b : Bell} {key : Option Noun} (hR : CaseDMR env R p q b key) {nb : NeedOrd} {goal : CGoalL CSet}
    (hdr : crdDrop (env.pure b) goal = false) (hnb : memoNeed key (env.need b) = some nb)
    {g g' : Gen (TreapMap mugF)} {nex : NextL CSet} (hi : GInv g goal)
    (h : R (Nomm.n2 p q (some (b, key))) goal region g = some (nex, g')) :
    GRes g goal g' nex := by
  rw [crd_model_n2MR env R p q b key hR nb goal region hdr hnb] at h
  obtain ⟨subNed, g1, e, h⟩ := bind_some h
  unfold crdCallMMR at h
  obtain ⟨⟨s, o⟩, g2, eb, h⟩ := bind_some h
  unfold crdTailMR at h
  obtain ⟨nexF, g3, ef, h⟩ := bind_some h
  obtain ⟨nexF', g4, e3, h⟩ := bind_some h
  obtain ⟨nexS, g5, e4, e5⟩ := bind_some h
  obtain ⟨hq2, hp2, l2, b2, hs⟩ := crd_goalsMR hi e eb
  have R2 := crd_fq_resR ihq hq2.2.1 hq2.2.2 ef
  have P3 := tail_pgoal hq2 hp2 R2 e3
  have ap : (lregs (Lazy.ofSure (lazyReg s : Sure CSet)) ++ lregs (Lazy.ofSure (Sure.bunt : Sure CSet))).Nodup := by
    rw [lregs_bunt, List.append_nil]; exact hp2.2.1
  obtain ⟨l, bb, i, s'⟩ := tail_res hq2 hp2 ap R2 e3 (ihp _ _ _ _ P3.1 e4) e5
  refine ⟨Nat.le_trans l2 l, Nat.le_trans b2 bb, i, fun r hr => ?_⟩
  rcases s' r hr with e' | e'
  · rw [lregs_bunt, List.append_nil, lregs_reg, List.mem_singleton] at e'
    subst e'
    exact Or.inl hs
  · exact Or.inl (Nat.le_trans l2 e')

/-- **What the dropped call at `mono` `&` through a ring returns**, at any memo key, against any
run `R` with `CaseDMR`. -/
theorem res_n2_dropMR {env : CallEnv} {R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)} {p q : Nomm} {region : List Nat}
    (ihp : ResForR R p region) (ihq : ResForR R q region)
    {b : Bell} {key : Option Noun} (hR : CaseDMR env R p q b key) {laz : Lazy CSet} {th : Jmp}
    (hpu : env.pure b = true) (hne : Lazy.noneEquivalentL laz = true) {g g' : Gen (TreapMap mugF)}
    {nex : NextL CSet} (hi : GInv g (CGoalL.next laz th))
    (h : R (Nomm.n2 p q (some (b, key))) (CGoalL.next laz th) region g = some (nex, g')) :
    GRes g (CGoalL.next laz th) g' nex := by
  have hd : g.drop = false := hi.2.1
  have hj : JmpIn (· < g.re) th := hi.2.2
  rw [crd_model_dropMR env R p q b key hR laz th region hpu hne] at h
  unfold crdTailMR at h
  obtain ⟨n2, g2, e1, h⟩ := bind_some h
  obtain ⟨n2', g3, e2, h⟩ := bind_some h
  obtain ⟨n1, g4, e3, e4⟩ := bind_some h
  have R2 := crd_fq_resR ihq hd hj e1
  have P3 := tail_pgoal (ginv_bunt_j hd hj) (linv_bunt _ _) R2 e2
  obtain ⟨l, bb, i, s⟩ := tail_res (ginv_bunt_j hd hj) (linv_bunt _ _) (by simp [lregs_bunt]) R2 e2
    (ihp _ _ _ _ P3.1 e3) e4
  refine ⟨l, bb, i, fun r hr => ?_⟩
  rcases s r hr with e | e
  · simp [lregs_bunt] at e
  · exact Or.inl e

/-- **What the direct call at `mono` `&` through a ring returns**, at any memo key, dropped or
not, on every goal with `GInv`, against any run `R` with `CaseDMR`. -/
theorem res_n2_directMR {env : CallEnv} {R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)} {p q : Nomm} {region : List Nat}
    {b : Bell} {key : Option Noun} (hR : CaseDMR env R p q b key)
    (ihp : ResForR R p region) (ihq : ResForR R q region)
    {nb : NeedOrd} (hnb : memoNeed key (env.need b) = some nb) :
    ResForR R (Nomm.n2 p q (some (b, key))) region := by
  intro goal g g' nex hi h
  cases hdr : crdDrop (env.pure b) goal with
  | false => exact res_n2_callMR ihp ihq hR hdr hnb hi h
  | true =>
    cases goal with
    | done => simp [crdDrop] at hdr
    | pick z o => simp [crdDrop] at hdr
    | next laz th =>
      simp only [crdDrop, Bool.and_eq_true] at hdr
      exact res_n2_dropMR ihp ihq hR hdr.1 hdr.2 hi h

/-! ## The direct call at any key as a part of a plain class -/

/-- **The direct call at any memo key, `mono` `&`, as a threaded part of the plain class**: the
ring link at `rin = ~` (`comp_run_n2_directXTTG`, `res_n2_directMR`) moved to `runLCM` by
`runLCMR_eq` (`p`, `q` and the call ring-free). -/
theorem partRT_n2_key {E : GenRest → Prop} {Y : GenRest → GenRest → Prop} {msup : Option Nomm}
    (hYk : YOk (XM E msup) Y) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) {p q : Nomm} {region : List Nat} {b : Bell} {key : Option Noun}
    (hrf : RingFreeN env (Nomm.n2 p q (some (b, key))))
    (P : PartRT env msup ctx (XM E msup) Y p region) (Q : PartRT env msup ctx (XM E msup) Y q region)
    (hcd : CodePure cod env b) {nb : NeedOrd} (hnb : memoNeed key (env.need b) = some nb)
    (hE : ∀ x, x.NoSoft → E x → ∃ x' sur SOF, Y x x' ∧ CallNounMT msup ctx p q b nb sur x x' (A 0) SOF key)
    (hpast : PastAt ctx env.cod (Nomm.n2 p q (some (b, key)))) :
    PartRT env msup ctx (XM E msup) Y (Nomm.n2 p q (some (b, key))) region := by
  have ep := runLCMR_fn_eq env true hrf.2.1 msup
  have eq := runLCMR_fn_eq env true hrf.2.2 msup
  have en := runLCMR_fn_eq env true hrf msup
  have P' : PartRTR env msup ctx (XM E msup) Y p region :=
    ⟨fun goal g hi => crxt_congr (P.link goal g hi) ep.symm, resForR_congr P.res ep.symm, P.past⟩
  have Q' : PartRTR env msup ctx (XM E msup) Y q region :=
    ⟨fun goal g hi => crxt_congr (Q.link goal g hi) eq.symm, resForR_congr Q.res eq.symm, Q.past⟩
  have hR := runLCMR_n2_directM env msup p q b key
  refine ⟨fun goal g hi => crxt_congr (comp_run_n2_directXTTG hYk h7 hcode env p q P' Q' b hcd Option.none
      (hrf.1 b key rfl) trivial key hR nb (fun x hx hEx => ?_) hnb goal g hi) en,
    resForR_congr (res_n2_directMR hR P'.res Q'.res hnb) en, hpast⟩
  obtain ⟨x', sur, SOF, hy, hT⟩ := hE x hx hEx
  exact ⟨x', sur, SOF, hy, callNounMTG_of_mt hT⟩

/-- **The direct call at any memo key, `mono` `|`, as a threaded part of the plain class**: the
ring link at `rin = ~` (`comp_run_n2_directNTTG`, `res_n2_directNR`) moved to `runLCM` by
`runLCMR_eq`. -/
theorem partRTN_n2_key {E : GenRest → Prop} {Y : GenRest → GenRest → Prop} {msup : Option Nomm}
    (hYk : YOk (XN E msup) Y) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) {p q : Nomm} {region : List Nat} {b : Bell} {key : Option Noun}
    (hrf : RingFreeN env (Nomm.n2 p q (some (b, key))))
    (P : PartRTN env msup ctx (XN E msup) Y p region) (Q : PartRTN env msup ctx (XN E msup) Y q region)
    (hcd : CodePure cod env b) {nb : NeedOrd} (hnb : memoNeed key (env.need b) = some nb)
    (hsof : (key.isNone && env.sof (made p msup) p q b nb) = false)
    (hE : ∀ x, x.NoSoft → E x → ∃ x' sur, Y x x' ∧ CallNounMT msup ctx p q b nb sur x x' (A 1) (A 1) key)
    (hpast : PastAt ctx env.cod (Nomm.n2 p q (some (b, key)))) :
    PartRTN env msup ctx (XN E msup) Y (Nomm.n2 p q (some (b, key))) region := by
  have ep := runLCMR_fn_eq env false hrf.2.1 msup
  have eq := runLCMR_fn_eq env false hrf.2.2 msup
  have en := runLCMR_fn_eq env false hrf msup
  have P' : PartRTNR env msup ctx (XN E msup) Y p region :=
    ⟨fun goal g hi => crxt_congr (P.link goal g hi) ep.symm, resForR_congr P.res ep.symm, P.past⟩
  have Q' : PartRTNR env msup ctx (XN E msup) Y q region :=
    ⟨fun goal g hi => crxt_congr (Q.link goal g hi) eq.symm, resForR_congr Q.res eq.symm, Q.past⟩
  refine ⟨fun goal g hi => crxt_congr (comp_run_n2_directNTTG hYk h7 hcode env p q P' Q' b hcd Option.none
      trivial key nb (fun x hx hEx => ?_) (hrf.1 b key rfl) hnb hsof (fun goal hdr => crd_model_n2NR (caseDNR_runLCMR env msup p q b key) nb goal region hdr hnb hsof)
        (fun laz th hpu hne => crd_model_dropNR (caseDNR_runLCMR env msup p q b key) laz th region hpu hne) goal g hi) en,
    resForR_congr (res_n2_directNR P'.res Q'.res (caseDNR_runLCMR env msup p q b key) hnb hsof) en, hpast⟩
  obtain ⟨x', sur, hy, hT⟩ := hE x hx hEx
  exact ⟨x', sur, hy, callNounMTG_of_mt hT⟩

end Compiler
end Formalization
