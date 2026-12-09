import lemmas.Glue.GuardNaryPlain
import lemmas.Ska.RawInvCLKIMidU
import lemmas.Ska.RawStCases

/-!
# `RunG` over track D's corrected mid-run fact `KIMidX` (track G, fifteenth pass)

Misfit 8 of `LEDGER.md` section 10: the named hypothesis `KIMid`
(`Glue/GuardCallsB.lean`) is FALSE (track D's `kimid_false`): a goal with two
bonds at one label sharing a register meets `GD`, and `cons [0 2] [0 3]`
returns a bond whose need holds that register twice.  Its corrected form,
track D's `KIMidX` (`Ska/RawInvCLKIMidU.lean`), is a THEOREM on all of
`NoSixC` (`kimidX_noSix`, direct and indirect calls).  It asks of a goal that
the registers of the WHOLE tree be distinct and below `re` (`Raw.GX`) and that
the tree have bonds and forks at distinct labels with entries below `bo`
(`Raw.LG`).  So the run-level guard is restated here with `GU r goal :=
GX r goal ∧ LU goal` (`LU`: `LabUniq` of a `%next` goal's lazy; the "entries
below `bo`" part comes from `GFL`, `lg_of`) in place of `GD r goal`:

* `RunGX`, `RunRX` (the result keeps `GXL` and `LabUniq`), `RSB` (an `RS`
  with the `bo` bound too), `KPA.andRB`;
* `rs_runX`, `rs_splitX`, `rs_intoX`, `rs_pastX`: `KIMidX.run`, `.split`,
  `.into`, `.past` as `RSB` facts; `GU.gd`: `GU` gives `GD` (`KIMidX.dn`,
  `lzS_dn_of_gxl`), so `kerfG`, `kpa_simpleNextLG`, `kpa_monoBlocksG` are
  used as they are;
* the arms `runGX_*`, the calls `kpa_callTailGX`, `kpa_callDMGX`,
  `kpa_callLIX`;
* **`runGX_lcm env`**: every run of `runLCM env true` on `NoSixC` keeps
  `InvA`, with NO hypothesis;
* **`top_kerfAX`**, **`guardMonoC_noSixX`** (from `StraightA` alone),
  `entryMono_noSixX`.

Track H7: `RunGX nn Jx`, `RunRX Jx` ask the goal's jumps to meet `Jx` (`True` at
`runLCM`, `NoA` at the hinted run, where `kimidX_lch` asks it); the arms are
stated at the case texts of `Ska/RawStCases.lean` (`consG`, `n3G`, ...) at the
identity lift, over the recursive runs (with `RunJ Jx` of the runs whose result
jump a later goal holds), so that `runLCM env true` and `runLCH env snd true`
are their instances (`Glue/GuardCallsH.lean`); `rs_runX` and `top_kerfAX` take
any `KIMidX`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map] {nn : Bool}
  {Jx : Jmp → Prop}

/-! ## The goal fact -/

/-- `LabUniq` of a `%next` goal's lazy. -/
def LU : CGoalL S → Prop
  | CGoalL.next laz _ => Raw.LabUniq laz
  | _ => True

/-- **The goal fact of `KIMidX`** at `re`: the registers of the whole tree
distinct and below `r`, the labels of each node distinct. -/
def GU (r : Nat) (goal : CGoalL S) : Prop := Raw.GX r goal ∧ LU goal

theorem GU.up {r r' : Nat} {goal : CGoalL S} (h : GU r goal) (hr : r ≤ r') : GU r' goal := by
  cases goal with
  | next laz th => exact ⟨Raw.gxl_up h.1 hr, h.2⟩
  | pick z o => exact ⟨trivial, trivial⟩
  | done => exact ⟨trivial, trivial⟩

/-- **`GU` gives `GD`** (track D's `lzS_dn_of_gxl`, the clause `KIMidX.dn`). -/
theorem GU.gd {r : Nat} {goal : CGoalL S} (h : GU r goal) : GD r goal := by
  cases goal with
  | next laz th => exact Raw.lzS_dn_of_gxl h.1
  | pick z o => trivial
  | done => trivial

theorem gxl_bunt (r : Nat) : Raw.GXL r (ofSure (Sure.bunt : Sure S)) := by
  unfold Raw.GXL; rw [Raw.sarR_ofSure]; simp [Sure.bunt, flattenNeed]

theorem gxl_reg {r x : Nat} (h : x < r) : Raw.GXL r (ofSure (lazyReg x : Sure S)) := by
  unfold Raw.GXL; rw [Raw.sarR_ofSure]; simp [lazyReg, flattenNeed]; exact h

theorem gxl_this {r x : Nat} (h : x < r) : Raw.GXL r (ofSure (⟨Need.this x, HoonSet.empty⟩ : Sure S)) := by
  unfold Raw.GXL; rw [Raw.sarR_ofSure]; simp [flattenNeed]; exact h

theorem gu_bunt (r : Nat) {th : Jmp} : GU r (CGoalL.next (ofSure (Sure.bunt : Sure S)) th) :=
  ⟨gxl_bunt r, Raw.labUniq_ofSure _⟩

theorem gu_reg {r x : Nat} (h : x < r) {th : Jmp} : GU r (CGoalL.next (ofSure (lazyReg x : Sure S)) th) :=
  ⟨gxl_reg h, Raw.labUniq_ofSure _⟩

/-- `LG` of a goal from `GFL` (its labels below `b0 ≤ bo`) and `LU`. -/
theorem lg_of {K0 : Nat → Nat → Prop} {b0 : Nat} {goal : CGoalL S} {g : Comp.Gen Map} (hg : GFL K0 b0 goal)
    (hu : LU goal) (hb : b0 ≤ g.bo) : Raw.LG goal g := by
  cases goal with
  | next laz th => exact ⟨hu, fun e he => Nat.lt_of_lt_of_le (lzL_ent laz hg.2.2 e he).1 hb⟩
  | pick z o => trivial
  | done => trivial

/-- `LL` of a lazy from its `FL` labels and `LabUniq`. -/
theorem ll_of {K0 : Nat → Nat → Prop} {b0 : Nat} {l : Lazy S} {g : Comp.Gen Map} (hl : LzL (FL K0 b0) l)
    (hu : Raw.LabUniq l) (hb : b0 ≤ g.bo) : Raw.LL l g :=
  ⟨hu, fun e he => Nat.lt_of_lt_of_le (lzL_ent l hl e he).1 hb⟩

/-! ## Facts on registers and labels beside `KPA` -/

/-- **Every run of `m` from a stage with `bo ≥ b0`, `re ≥ r0` returns a
result in `Q re'`.** -/
def RSB {α : Type} (b0 r0 : Nat) (Q : Nat → α → Prop) (m : CM Map α) : Prop :=
  ∀ (g : Comp.Gen Map) x g', b0 ≤ g.bo → r0 ≤ g.re → m g = some (x, g') → Q g'.re x

theorem KPA.andRB {α : Type} {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {P : (Nat → Nat → Prop) → Nat → Nat → α → Prop}
    {Q : Nat → α → Prop} {m : CM Map α} (h : KPA nn K0 b0 r0 P m) (hq : RSB b0 r0 Q m) :
    KPA nn K0 b0 r0 (fun K b r x => P K b r x ∧ Q r x) m := by
  constructor
  intro K g x g' hI h0 hX e
  obtain ⟨K', hI', X, p⟩ := h.k K g x g' hI h0 hX e
  exact ⟨K', hI', X, p, hq g x g' hX.1 hX.2.1 e⟩

/-! ## Runs with `GU` -/

/-- **A run keeps `InvA` and returns `RN`** for every goal with `FL` jumps
that meets `GU` and whose jumps meet `Jx` (track H7: `Jx = NoA` at the hinted
run, whose `KIMidX` asks it; `fun _ => True` at `runLCM`). -/
def RunGX (nn : Bool) (Jx : Jmp → Prop) (run : CGoalL S → List Nat → CM Map (NextL S)) : Prop :=
  ∀ (K0 : Nat → Nat → Prop) b0 r0 (goal : CGoalL S) region, GFL K0 b0 goal → GU r0 goal → Raw.GoalJ Jx goal →
    KPA nn K0 b0 r0 RN (run goal region)

theorem RunGX.congr {run run' : CGoalL S → List Nat → CM Map (NextL S)} (h : RunGX nn Jx run)
    (e : ∀ goal region, run' goal region = run goal region) : RunGX nn Jx run' :=
  fun K0 b0 r0 goal region hg hd hj => by rw [e]; exact h K0 b0 r0 goal region hg hd hj

/-- **A run returns a lazy whose tree meets `GXL` and `LabUniq`.** -/
def RunRX (Jx : Jmp → Prop) (run : CGoalL S → List Nat → CM Map (NextL S)) : Prop :=
  ∀ (K0 : Nat → Nat → Prop) b0 r0 (goal : CGoalL S) region, GFL K0 b0 goal → GU r0 goal → Raw.GoalJ Jx goal →
    RSB (Map := Map) b0 r0 (fun r (n : NextL S) => Raw.GXL r n.laz ∧ Raw.LabUniq n.laz) (run goal region)

/-- **`KIMidX.run` as `RunRX`** (any run `R`, class `C`, jump fact `Jx`). -/
theorem rs_runX {C : Nomm → Prop} {R : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)}
    (D : Raw.KIMidX S Map C R Jx) {nm : Nomm} (hn : C nm) (sup : Option Nomm) : RunRX Jx (R sup nm) := by
  intro K0 b0 r0 goal region hg hu hj g x g' hb hr e
  have H := D.run nm sup hn goal region g g' x hj (hu.up hr).1 (lg_of hg hu.2 hb) e
  exact ⟨H.1, H.2.1⟩

/-- A run's result jump meets `Jx` (`RunJ`, as `RSB`). -/
theorem rsJ_run {b0 r0 : Nat} {rp : CGoalL S → List Nat → CM Map (NextL S)} (h : Raw.RunJ Jx rp) {goal : CGoalL S}
    (hg : Raw.GoalJ Jx goal) (region : List Nat) :
    RSB (Map := Map) b0 r0 (fun _ (n : NextL S) => Jx n.th) (rp goal region) :=
  fun g x g' _ _ e => h goal region g x g' hg e

/-- `+past` hands on its input's jump or a `jmp0`. -/
theorem rsJ_pastL (hJ : ∀ o, Jx (jmp0 o)) {b0 r0 : Nat} (cod : Bell → Option Bool) {nex : NextL S} (h : Jx nex.th)
    (nom : Nomm) (region : List Nat) :
    RSB (Map := Map) b0 r0 (fun _ (n : NextL S) => Jx n.th) (pastL cod nex nom region) := by
  intro g x g' _ _ e
  rcases Raw.pastL_th e with h' | h' <;> rw [h']
  · exact h
  · exact hJ _

theorem rs_splitX (env : CallEnv) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {nex : NextL S}
    (hx : Raw.GXL r0 nex.laz) (hu : Raw.LabUniq nex.laz) (hl : LzL (FL K0 b0) nex.laz) :
    RSB (Map := Map) b0 r0 (fun r (x : Lazy S × Lazy S × Nat) =>
      (Raw.GXL r x.1 ∧ Raw.LabUniq x.1) ∧ (Raw.GXL r x.2.1 ∧ Raw.LabUniq x.2.1)) (splitL nex) := by
  intro g x g' hb hr e
  obtain ⟨a1, a2, l1, l2⟩ := (Raw.kimidX_noSix (S := S) (Map := Map) env).split nex g g' x (Raw.gxl_up hx hr)
    (ll_of hl hu hb) e
  exact ⟨⟨a1, l1.1⟩, a2, l2.1⟩

theorem rs_intoX (env : CallEnv) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {nex : NextL S}
    (hx : Raw.GXL r0 nex.laz) (hu : Raw.LabUniq nex.laz) (hl : LzL (FL K0 b0) nex.laz) (axe : Nat) :
    RSB (Map := Map) b0 r0 (fun r (x : Lazy S × Lazy S × Nat) =>
      (Raw.GXL r x.1 ∧ Raw.LabUniq x.1) ∧ (Raw.GXL r x.2.1 ∧ Raw.LabUniq x.2.1)) (intoL nex axe) := by
  intro g x g' hb hr e
  obtain ⟨a1, a2, l1, l2⟩ := (Raw.kimidX_noSix (S := S) (Map := Map) env).into nex axe g g' x (Raw.gxl_up hx hr)
    (ll_of hl hu hb) e
  exact ⟨⟨a1, l1.1⟩, a2, l2.1⟩

theorem rs_pastX (env : CallEnv) (cod : Bell → Option Bool) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {nex : NextL S}
    (hx : Raw.GXL r0 nex.laz) (hu : Raw.LabUniq nex.laz) (hl : LzL (FL K0 b0) nex.laz) (nom : Nomm)
    (region : List Nat) :
    RSB (Map := Map) b0 r0 (fun r (n : NextL S) => Raw.GXL r n.laz ∧ Raw.LabUniq n.laz)
      (pastL cod nex nom region) := by
  intro g x g' hb hr e
  obtain ⟨a, l⟩ := (Raw.kimidX_noSix (S := S) (Map := Map) env).past cod nex nom region g g' x (Raw.gxl_up hx hr)
    (ll_of hl hu hb) e
  exact ⟨a, l.1⟩

/-! ## `+simple-next` and the calls -/

/-- **`+simple-next`** under a goal with `FL` jumps that meets `GU`. -/
theorem kpa_simpleNextLGX {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {goal : CGoalL S} (hg : GFL K0 b0 goal)
    (hd : GU r0 goal) :
    KPA nn K0 b0 r0 (fun K bo r (n : NextL S) => FL K bo n.th.there ∧ JOK n.th ∧ LzL (FL K bo) n.laz ∧
      (Raw.GXL r n.laz ∧ Raw.LabUniq n.laz)) (simpleNextL goal : CM Map (NextL S)) := by
  cases goal with
  | next laz th => exact KPA.pure' fun K b r X => ⟨hg.1.up X, hg.2.1, hg.2.2.up X, Raw.gxl_up hd.1 X.2.1, hd.2⟩
  | done =>
    refine KPA.bind' KPA.re' fun r K1 b1 r1 X1 hr => KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simp [getJmps]))
      (by simp [getJmps])) fun o K2 b2 r2 X2 ho => KPA.pure' fun K b r' X =>
        ⟨ho.up X, jok_jmp0 _, lzL_ofSure _ _, gxl_this (lt_up (lt_up hr.2 X2) X), Raw.labUniq_ofSure _⟩
  | pick z o =>
    refine KPA.bind' KPA.re' fun r K1 b1 r1 X1 hr => KPA.bind' (KPA.emit' (blockOK_nil _ _ ?_) ?_)
      fun o' K2 b2 r2 X2 ho => KPA.pure' fun K b r' X =>
        ⟨ho.up X, jok_jmp0 _, lzL_ofSure _ _, gxl_this (lt_up (lt_up hr.2 X2) X), Raw.labUniq_ofSure _⟩
    · intro j hj; simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact hg.2.1
      · exact hg.2.2.2
    · intro j hj; simp only [getJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact hg.1.up X1
      · exact hg.2.2.1.up X1

/-- A run's result, then `+past`: `RN` and the jump fact, handed to the rest (the tails of the calls, `%5`,
`%cons`, ...). -/
theorem kpa_runPastJ (hJ : ∀ o, Jx (jmp0 o)) (cod : Bell → Option Bool) {rq : CGoalL S → List Nat → CM Map (NextL S)}
    (hq : RunGX nn Jx rq) (jq : Raw.RunJ Jx rq) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {goal : CGoalL S}
    (hg : GFL K0 b0 goal) (hd : GU r0 goal) (hj : Raw.GoalJ Jx goal) (p : Nomm) (region : List Nat) {β : Type}
    {Q : (Nat → Nat → Prop) → Nat → Nat → β → Prop} {k : NextL S → CM Map β}
    (hk : ∀ n K b r, XB K0 b0 r0 K b r → RN K b r n ∧ Jx n.th → KPA nn K b r Q (k n)) :
    KPA nn K0 b0 r0 Q (do
      let n ← rq goal region
      let n ← pastL cod n p region
      k n : CM Map β) :=
  KPA.bind' (KPA.andRB (hq _ _ _ _ _ hg hd hj) (rsJ_run jq hj region)) fun _ _ _ _ X1 h1 =>
    KPA.bind' (KPA.andRB (kpa_pastL cod h1.1 p region) (rsJ_pastL hJ cod h1.2 p region)) fun n2 K2 b2 r2 X2 h2 =>
      hk n2 K2 b2 r2 (X1.trans X2) h2

/-- The tail of the direct call, with `RunGX` parts. -/
theorem kpa_callTailGX {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (cod : Bell → Option Bool) (hJ : ∀ o, Jx (jmp0 o))
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (hp : RunGX nn Jx rp) (hq : RunGX nn Jx rq) (jq : Raw.RunJ Jx rq)
    (p q : Nomm) (region : List Nat) (laz : Lazy S) (th : Jmp) (hth : FL K0 b0 th.there) (hj : JOK th) (hjx : Jx th)
    (hl : LzL (FL K0 b0) laz) (hd : Raw.GXL r0 laz ∧ Raw.LabUniq laz) :
    KPA nn K0 b0 r0 RN (do
      let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, th⟩
        else rq (CGoalL.next (ofSure Sure.bunt) th) region : CM Map (NextL S))
      let nexFol ← pastL cod nexFol p region
      let nexSub ← rp (CGoalL.next laz nexFol.th) region
      copyL nexSub nexFol.laz : CM Map (NextL S)) := by
  refine KPA.bind' (P := fun K b r (n : NextL S) => RN K b r n ∧ Jx n.th) ?_ fun n1 K1 bb1 r1 X1 h1 => ?_
  · split
    · exact KPA.pure' fun K b r X => ⟨⟨hth.up X, hj, lzL_ofSure _ _⟩, hjx⟩
    · exact KPA.andRB (hq _ _ _ _ _ (gfl_next hth hj (lzL_ofSure _ _)) (gu_bunt _) (Raw.goalJ_next hjx))
        (rsJ_run jq (Raw.goalJ_next hjx) region)
  refine KPA.bind' (KPA.andRB (kpa_pastL cod h1.1 p region) (rsJ_pastL hJ cod h1.2 p region))
    fun n2 K2 bb2 r2 X2 h2 => ?_
  refine KPA.bind' (hp _ _ _ _ _ (gfl_next h2.1.1 h2.1.2.1 (hl.up (X1.trans X2)))
    ⟨Raw.gxl_up hd.1 (X1.trans X2).2.1, hd.2⟩ (Raw.goalJ_next h2.2)) fun n3 K3 bb3 r3 X3 h3 => ?_
  exact kpa_copyL h3 (h2.1.2.2.up X3)

/-- **The direct call with `mono` `&` keeps `InvA`**, with `RunGX` parts. -/
theorem kpa_callDMGX (hk : KerfG S Map nn) (env : CallEnv) (hJ : ∀ o, Jx (jmp0 o))
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (hp : RunGX nn Jx rp) (hq : RunGX nn Jx rq) (jq : Raw.RunJ Jx rq)
    (p q : Nomm) (bl : Bell) (key : Option Noun) {K0 : Nat → Nat → Prop}
    {b0 r0 : Nat} {goal : CGoalL S} (hg : GFL K0 b0 goal) (hd : GU r0 goal) (hj : Raw.GoalJ Jx goal)
    (region : List Nat) :
    KPA nn K0 b0 r0 RN (callDM env rp rq p q bl key goal region : CM Map (NextL S)) := by
  have hpath : ∀ (key' : Option Noun) (bNed : NeedOrd),
      KPA nn K0 b0 r0 RN (callPathDM env rp rq p q bl key' bNed goal region : CM Map (NextL S)) := by
    intro key' bNed
    unfold callPathDM
    refine KPA.bind' (kpa_needOrd _) fun subNed K1 bb1 r1 X1 _ => ?_
    refine KPA.bind' (kpa_monoBlocksG hk bl key' subNed (hg.up X1) (hd.gd.up X1.2.1)) fun x K2 bb2 r2 X2 hx => ?_
    rcases x with ⟨sp, cb⟩
    exact kpa_callTailGX env.cod hJ hp hq jq p q region _ (jmp0 cb) hx.1 (jok_jmp0 _) (hJ _) (lzL_ofSure _ _)
      ⟨gxl_reg hx.2, Raw.labUniq_ofSure _⟩
  have hnone : KPA nn K0 b0 r0 RN (match key, env.ring bl, env.need bl with
      | Option.none, Option.none, some bNed => callPathDM env rp rq p q bl Option.none bNed goal region
      | some k, _, need =>
        match memoNeed (some k) need with
        | some bNed => callPathDM env rp rq p q bl (some k) bNed goal region
        | Option.none => fun _ => Option.none
      | _, _, _ => fun _ => Option.none : CM Map (NextL S)) := by
    split
    · exact hpath _ _
    · split
      · exact hpath _ _
      · exact KPA.fail
    · exact KPA.fail
  unfold callDM
  cases goal with
  | next laz th =>
    by_cases hc : (env.pure bl && noneEquivalentL laz) = true
    · simp only [hc, ↓reduceIte]
      exact kpa_callTailGX env.cod hJ hp hq jq p q region _ th hg.1 hg.2.1 (hj th (List.mem_singleton_self _)) (lzL_ofSure _ _)
        ⟨gxl_bunt _, Raw.labUniq_ofSure _⟩
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]
      exact hnone
  | pick z o => exact hnone
  | done => exact hnone

/-- **The indirect call keeps `InvA`**, with `RunGX` parts. -/
theorem kpa_callLIX (hk : KerfG S Map nn) (env : CallEnv) (hJ : ∀ o, Jx (jmp0 o))
    {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (hp : RunGX nn Jx rp) (hq : RunGX nn Jx rq) (jq : Raw.RunJ Jx rq)
    (p q : Nomm) (sup : Option Nomm) {K0 : Nat → Nat → Prop} {b0 r0 : Nat}
    {goal : CGoalL S} (hg : GFL K0 b0 goal) (hd : GU r0 goal) (region : List Nat) :
    KPA nn K0 b0 r0 RN (callL env rp rq p q Option.none sup goal region : CM Map (NextL S)) := by
  unfold callL
  refine KPA.bind' (kpa_simpleNextLG hg hd.gd) fun nex K1 b1 r1 X1 hn => ?_
  refine KPA.bind' (hk K1 b1 r1 nex hn.1 hn.2.1 hn.2.2.1 hn.2.2.2) fun op K2 b2 r2 X2 hop => ?_
  rcases op with ⟨out, pro⟩
  refine KPA.bind' KPA.re' fun rS K3 b3 r3 X3 hS => ?_
  refine KPA.bind' KPA.re' fun rF K4 b4 r4 X4 hF => ?_
  refine KPA.bind' (KPA.emit' (blockOK_one _ _ _ rfl (by simp [getJmps, jok_jmp0])) ?_) fun o K5 b5 r5 X5 ho => ?_
  · intro j hj; simp only [getJmps, List.mem_singleton] at hj; subst hj; exact (hop.1.up X3).up X4
  refine kpa_runPastJ hJ env.cod hq jq (gfl_next ho (jok_jmp0 _) (lzL_ofSure _ _)) (gu_reg (lt_up hF.2 X5))
    (Raw.goalJ_next (hJ _)) p region fun n2 K7 b7 r7 X7 h2 => ?_
  refine KPA.bind' (hp _ _ _ _ _ (gfl_next h2.1.1 h2.1.2.1 (lzL_ofSure _ _))
    (gu_reg (lt_up (lt_up (lt_up hS.2 X4) X5) X7)) (Raw.goalJ_next h2.2)) fun n3 K8 b8 r8 X8 h3 => ?_
  exact kpa_copyL h3 (h2.1.2.2.up X8)

/-! ## The arms, over the case texts of `Ska/RawStCases.lean` (track H7)

Each arm is stated at the generic text at the identity lift with the recursive runs as parameters
(`RunGX nn Jx`, their result jumps `RunJ Jx`, `Jx` true at every `jmp0`): `runLCM env true` and
`runLCH env snd true` are these texts (`rfl`). -/

section arms

variable (env : CallEnv)

theorem runGX_n0 (sup : Option Nomm) (ax : Nat) : RunGX nn Jx (runLCM (S := S) (Map := Map) env true sup (Nomm.n0 ax)) :=
  fun K0 b0 r0 goal region hg hd _ => runG_n0 env sup ax K0 b0 r0 goal region hg hd.gd

theorem runGX_n1 (sup : Option Nomm) (k : Noun) : RunGX nn Jx (runLCM (S := S) (Map := Map) env true sup (Nomm.n1 k)) :=
  fun K0 b0 r0 goal region hg hd _ => runG_n1 env sup k K0 b0 r0 goal region hg hd.gd

theorem runGX_n3G (hJ : ∀ o, Jx (jmp0 o)) {rp : CGoalL S → List Nat → CM Map (NextL S)} (ih : RunGX nn Jx rp) :
    RunGX nn Jx (Raw.n3G (fun m => m) collapseLazyAtomL rp) := by
  intro K0 b0 r0 goal region hg hd hj
  cases goal with
  | next laz th =>
    simp only [Raw.n3G]
    refine KPA.ite' _ (fun _ => ih _ _ _ _ _ hg hd hj) fun _ => ?_
    refine KPA.bind' (kpa_collapseLazyAtomL (nex := ⟨laz, th⟩) hg) fun a K1 b1 r1 X1 ha => ?_
    split
    · exact KPA.fail
    · rename_i r o
      refine KPA.bind' (kpa_forl r o (ha (r, o) rfl)) fun x K2 b2 r2 X2 hx => ?_
      obtain ⟨z, o'⟩ := x
      refine KPA.bind' KPA.re' fun r' K3 b3 r3 X3 hr' => ?_
      refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (jok_two rfl (jok_jmp0 _) (jok_jmp0 _)))
        (fl_two rfl (hx.1.up X3) (hx.2.up X3))) fun oc K4 b4 r4 X4 hoc => ?_
      exact ih _ _ _ _ _ (gfl_next hoc (jok_jmp0 _) (lzL_ofSure _ _)) (gu_reg (lt_up hr'.2 X4)) (Raw.goalJ_next (hJ _))
  | pick z o =>
    simp only [Raw.n3G]
    refine KPA.bind' KPA.re' fun r K1 b1 r1 X1 hr => ?_
    refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (jok_two rfl hg.2.1 hg.2.2.2))
      (fl_two rfl (hg.1.up X1) (hg.2.2.1.up X1))) fun oc K2 b2 r2 X2 hoc => ?_
    exact ih _ _ _ _ _ (gfl_next hoc (jok_jmp0 _) (lzL_ofSure _ _)) (gu_reg (lt_up hr.2 X2)) (Raw.goalJ_next (hJ _))
  | done =>
    simp only [Raw.n3G]
    refine KPA.bind' kpa_doneBlocks fun x K1 b1 r1 X1 hx => ?_
    obtain ⟨o0, o1⟩ := x
    refine KPA.bind' KPA.re' fun r K2 b2 r2 X2 hr => ?_
    refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (jok_two rfl (jok_jmp0 _) (jok_jmp0 _)))
      (fl_two rfl (hx.1.up X2) (hx.2.up X2))) fun oc K3 b3 r3 X3 hoc => ?_
    exact ih _ _ _ _ _ (gfl_next hoc (jok_jmp0 _) (lzL_ofSure _ _)) (gu_reg (lt_up hr.2 X3)) (Raw.goalJ_next (hJ _))

theorem runGX_n4G (hJ : ∀ o, Jx (jmp0 o)) {rp : CGoalL S → List Nat → CM Map (NextL S)} (ih : RunGX nn Jx rp) :
    RunGX nn Jx (Raw.n4G (fun m => m) collapseLazyAtomL rp) := by
  intro K0 b0 r0 goal region hg hd hj
  cases goal with
  | done =>
    simp only [Raw.n4G]
    refine KPA.bind' KPA.re' fun pro K1 b1 r1 X1 _ => ?_
    refine KPA.bind' KPA.re' fun arg K2 b2 r2 X2 harg => ?_
    refine KPA.bind' (KPA.emit' (blockOK_one _ _ _ rfl (jok_none rfl)) (fl_none rfl)) fun o K3 b3 r3 X3 ho => ?_
    exact ih _ _ _ _ _ (gfl_next ho (jok_jmp0 _) (lzL_ofSure _ _)) (gu_reg (lt_up harg.2 X3)) (Raw.goalJ_next (hJ _))
  | pick z o =>
    simp only [Raw.n4G]
    refine KPA.bind' KPA.re' fun pro K1 b1 r1 X1 _ => ?_
    refine KPA.bind' KPA.re' fun arg K2 b2 r2 X2 harg => ?_
    have X12 := X1.trans X2
    refine KPA.bind' (KPA.emit' (blockOK_one _ _ _ rfl (jok_two rfl hg.2.1 hg.2.2.2))
      (fl_two rfl (hg.1.up X12) (hg.2.2.1.up X12))) fun o K3 b3 r3 X3 ho => ?_
    exact ih _ _ _ _ _ (gfl_next ho (jok_jmp0 _) (lzL_ofSure _ _)) (gu_reg (lt_up harg.2 X3)) (Raw.goalJ_next (hJ _))
  | next laz th =>
    simp only [Raw.n4G]
    refine KPA.bind' (kpa_collapseLazyAtomL (nex := ⟨laz, th⟩) hg) fun a K1 b1 r1 X1 ha => ?_
    refine KPA.bind' (P := fun K b _ (x : Nat × Nat) => FL K b x.2) ?_ fun x K2 b2 r2 X2 hx => ?_
    · split
      · rename_i x
        exact KPA.pure' fun K b r X => (ha x rfl).up X
      · refine KPA.bind' KPA.re' fun r K2 b2 r2 X2 _ => ?_
        exact KPA.ite' _ (fun _ => KPA.pure' fun K b r' X => (hg.1.up (X1.trans X2)).up X) fun _ => KPA.fail
    · obtain ⟨pro, th'⟩ := x
      refine KPA.bind' KPA.re' fun arg K3 b3 r3 X3 harg => ?_
      refine KPA.bind' (KPA.emit' (blockOK_one _ _ _ rfl (by simp [getJmps, jok_jmp0]))
        (fl_one (hx.up X3))) fun o K4 b4 r4 X4 ho => ?_
      exact ih _ _ _ _ _ (gfl_next ho (jok_jmp0 _) (lzL_ofSure _ _)) (gu_reg (lt_up harg.2 X4)) (Raw.goalJ_next (hJ _))

/-- The two runs, `+past` and `+copy` of `%5` and of the indirect tail. -/
theorem kpa_twoRegsX (hJ : ∀ o, Jx (jmp0 o)) {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (ihp : RunGX nn Jx rp)
    (ihq : RunGX nn Jx rq) (jq : Raw.RunJ Jx rq) (p : Nomm) {K0 : Nat → Nat → Prop} {b0 r0 : Nat}
    {rp' rq' o : Nat} (hrp : rp' < r0) (hrq : rq' < r0) (ho : FL K0 b0 o) (region : List Nat) :
    KPA nn K0 b0 r0 RN (do
      let nexq ← rq (CGoalL.next (ofSure (lazyReg rq')) (jmp0 o)) region
      let nexq ← pastL env.cod nexq p region
      let nexp ← rp (CGoalL.next (ofSure (lazyReg rp')) nexq.th) region
      copyL nexp nexq.laz : CM Map (NextL S)) := by
  refine kpa_runPastJ hJ env.cod ihq jq (gfl_next ho (jok_jmp0 _) (lzL_ofSure _ _)) (gu_reg hrq)
    (Raw.goalJ_next (hJ _)) p region fun n2 K2 b2 r2 X2 h2 => ?_
  refine KPA.bind' (ihp _ _ _ _ _ (gfl_next h2.1.1 h2.1.2.1 (lzL_ofSure _ _)) (gu_reg (lt_up hrp X2))
    (Raw.goalJ_next h2.2)) fun n3 K3 b3 r3 X3 h3 => ?_
  exact kpa_copyL h3 (h2.1.2.2.up X3)

theorem runGX_n5G (hJ : ∀ o, Jx (jmp0 o)) {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (ihp : RunGX nn Jx rp)
    (ihq : RunGX nn Jx rq) (jq : Raw.RunJ Jx rq) (p : Nomm) :
    RunGX nn Jx (Raw.n5G (fun m => m) env.cod collapseLazyAtomL rp rq p) := by
  intro K0 b0 r0 goal region hg hd hj
  simp only [Raw.n5G]
  refine KPA.bind' KPA.re' fun rp' K1 b1 r1 X1 hrp => ?_
  refine KPA.bind' KPA.re' fun rq' K2 b2 r2 X2 hrq => ?_
  have X12 := X1.trans X2
  refine KPA.bind' (P := fun K b _ (o : Nat) => FL K b o) ?_ fun o K3 b3 r3 X3 ho =>
    kpa_twoRegsX env hJ ihp ihq jq p (lt_up (lt_up hrp.2 X2) X3) (lt_up hrq.2 X3) ho region
  cases goal with
  | pick z o =>
    exact KPA.emit' (blockOK_nil _ _ (jok_two rfl hg.2.1 hg.2.2.2)) (fl_two rfl (hg.1.up X12) (hg.2.2.1.up X12))
  | done =>
    refine KPA.bind' kpa_doneBlocks fun x K3 b3 r3 X3 hx => ?_
    obtain ⟨o0, o1⟩ := x
    exact KPA.emit' (blockOK_nil _ _ (jok_two rfl (jok_jmp0 _) (jok_jmp0 _))) (fl_two rfl hx.1 hx.2)
  | next laz th =>
    refine KPA.bind' (kpa_collapseLazyAtomL (nex := ⟨laz, th⟩) (RN.up (rr := r0) (n := ⟨laz, th⟩) hg X12 r2))
      fun a K3 b3 r3 X3 ha => ?_
    split
    · refine KPA.ite' _ (fun _ => ?_) fun _ => KPA.fail
      exact KPA.emit' (blockOK_one _ _ _ rfl (by simp [getJmps, jok_jmp0])) (fl_one ((hg.1.up X12).up X3))
    · rename_i r o
      refine KPA.bind' (kpa_forl r o (ha (r, o) rfl)) fun x K4 b4 r4 X4 hx => ?_
      obtain ⟨z, o'⟩ := x
      exact KPA.emit' (blockOK_nil _ _ (jok_two rfl (jok_jmp0 _) (jok_jmp0 _))) (fl_two rfl hx.1 hx.2)

theorem runGX_n7G {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (ihp : RunGX nn Jx rp) (ihq : RunGX nn Jx rq)
    (dq : RunRX Jx rq) (jq : Raw.RunJ Jx rq) :
    RunGX nn Jx (fun goal region => do
      let nex ← rq goal region
      rp nex.goal region : CGoalL S → List Nat → CM Map (NextL S)) := by
  intro K0 b0 r0 goal region hg hd hj
  refine KPA.bind' (KPA.andRB (KPA.andRB (ihq _ _ _ _ _ hg hd hj) (dq _ _ _ _ _ hg hd hj)) (rsJ_run jq hj region))
    fun nex K1 b1 r1 X1 hn => ?_
  exact ihp _ _ _ _ _ (gfl_next hn.1.1.1 hn.1.1.2.1 hn.1.1.2.2) hn.1.2 (Raw.goalJ_next hn.2)

theorem runGX_consG (hJ : ∀ o, Jx (jmp0 o)) {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (ihp : RunGX nn Jx rp)
    (ihq : RunGX nn Jx rq) (jq : Raw.RunJ Jx rq) (p q : Nomm) :
    RunGX nn Jx (Raw.consG (fun m => m) env.cod rp rq p q) := by
  intro K0 b0 r0 goal region hg hd hj
  simp only [Raw.consG]
  refine KPA.bind' (P := fun K b r (goal' : CGoalL S) => GFL K b goal' ∧ GU r goal' ∧ Raw.GoalJ Jx goal') ?_
    fun goal' K1 b1 r1 X1 hg1 => ?_
  · cases goal with
    | done =>
      refine KPA.bind' KPA.re' fun r K1 b1 r1 X1 hr => ?_
      refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (jok_none rfl)) (fl_none rfl)) fun o K2 b2 r2 X2 ho => ?_
      exact KPA.pure' fun K b r' X => ⟨gfl_next (ho.up X) (jok_jmp0 _) (lzL_ofSure _ _),
        gu_reg (lt_up (lt_up hr.2 X2) X), Raw.goalJ_next (hJ _)⟩
    | pick z o => exact KPA.pure' fun K b r X => ⟨hg.up X, ⟨trivial, trivial⟩, hj⟩
    | next laz th => exact KPA.pure' fun K b r X => ⟨hg.up X, GU.up (goal := CGoalL.next laz th) hd X.2.1, hj⟩
  obtain ⟨hg1, hd1, hj1⟩ := hg1
  cases goal' with
  | pick z o =>
    refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (jok_none rfl)) (fl_none rfl)) fun o K2 b2 r2 X2 ho => ?_
    refine kpa_runPastJ hJ env.cod ihq jq (gfl_next ho (jok_jmp0 _) (lzL_ofSure _ _)) (gu_bunt _)
      (Raw.goalJ_next (hJ _)) p region fun n2 K4 b4 r4 X4 h2 => ?_
    refine KPA.bind' (ihp _ _ _ _ _ (gfl_next h2.1.1 h2.1.2.1 (lzL_ofSure _ _)) (gu_bunt _) (Raw.goalJ_next h2.2))
      fun n3 K5 b5 r5 X5 h3 => ?_
    exact kpa_copyL h3 (h2.1.2.2.up X5)
  | next laz th =>
    refine KPA.bind' (KPA.andRB (kpa_splitL (nex := ⟨laz, th⟩) hg1)
      (rs_splitX env (nex := ⟨laz, th⟩) hd1.1 hd1.2 hg1.2.2)) fun x K2 b2 r2 X2 hx => ?_
    obtain ⟨hed, tel, o⟩ := x
    obtain ⟨⟨lh, lt, lo⟩, ⟨dh, uh⟩, ⟨dt, ut⟩⟩ := hx
    refine KPA.bind' (KPA.andRB (KPA.andRB (kpa_pastL (nex := ⟨hed, jmp0 o⟩) env.cod ⟨lo, jok_jmp0 _, lh⟩ q region)
      (rs_pastX env env.cod (nex := ⟨hed, jmp0 o⟩) dh uh lh q region))
      (rsJ_pastL (nex := ⟨hed, jmp0 o⟩) hJ env.cod (hJ o) q region)) fun nh K3 b3 r3 X3 hh => ?_
    refine kpa_runPastJ hJ env.cod ihq jq (gfl_next hh.1.1.1 hh.1.1.2.1 (lt.up X3))
      ⟨Raw.gxl_up dt X3.2.1, ut⟩ (Raw.goalJ_next hh.2) p region fun n2' K5 b5 r5 X5 h2' => ?_
    refine KPA.bind' (ihp _ _ _ _ _ (gfl_next h2'.1.1 h2'.1.2.1 (hh.1.1.2.2.up X5))
      ⟨Raw.gxl_up hh.1.2.1 X5.2.1, hh.1.2.2⟩ (Raw.goalJ_next h2'.2)) fun n1 K6 b6 r6 X6 h1 => ?_
    exact kpa_copyL h1 (h2'.1.2.2.up X6)
  | done => exact KPA.fail

theorem runGX_n10G (hJ : ∀ o, Jx (jmp0 o)) {rv rq : CGoalL S → List Nat → CM Map (NextL S)} (ihv : RunGX nn Jx rv)
    (ihq : RunGX nn Jx rq) (jv : Raw.RunJ Jx rv) (a : Nat) (v q : Nomm) :
    RunGX nn Jx (Raw.n10G (fun m => m) env.cod rv rq a v q) := by
  intro K0 b0 r0 goal region hg hd hj
  simp only [Raw.n10G]
  refine KPA.bind' (kpa_simpleNextLGX hg hd) fun nex K1 b1 r1 X1 hn => ?_
  refine KPA.bind' (KPA.andRB (kpa_intoL (nex := nex) ⟨hn.1, hn.2.1, hn.2.2.1⟩ a)
    (rs_intoX env hn.2.2.2.1 hn.2.2.2.2 hn.2.2.1 a)) fun x K2 b2 r2 X2 hx => ?_
  obtain ⟨don, rec, o⟩ := x
  obtain ⟨⟨ld, lr, lo⟩, ⟨dd, ud⟩, ⟨dr, ur⟩⟩ := hx
  refine KPA.bind' (KPA.andRB (KPA.andRB (kpa_pastL (nex := ⟨rec, jmp0 o⟩) env.cod ⟨lo, jok_jmp0 _, lr⟩ v region)
    (rs_pastX env env.cod (nex := ⟨rec, jmp0 o⟩) dr ur lr v region))
    (rsJ_pastL (nex := ⟨rec, jmp0 o⟩) hJ env.cod (hJ o) v region)) fun nr K3 b3 r3 X3 hr => ?_
  refine kpa_runPastJ hJ env.cod ihv jv (gfl_next hr.1.1.1 hr.1.1.2.1 (ld.up X3))
    ⟨Raw.gxl_up dd X3.2.1, ud⟩ (Raw.goalJ_next hr.2) q region fun n2' K5 b5 r5 X5 h2' => ?_
  refine KPA.bind' (ihq _ _ _ _ _ (gfl_next h2'.1.1 h2'.1.2.1 (hr.1.1.2.2.up X5))
    ⟨Raw.gxl_up hr.1.2.1 X5.2.1, hr.1.2.2⟩ (Raw.goalJ_next h2'.2)) fun n1 K6 b6 r6 X6 h1 => ?_
  exact kpa_copyL h1 (h2'.1.2.2.up X6)

/-- **The case `%2` with `mono` `&`** (`callLM env true`: the direct call `callDM`, the indirect `callL`). -/
theorem runGX_n2G (hJ : ∀ o, Jx (jmp0 o)) {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (ihp : RunGX nn Jx rp)
    (ihq : RunGX nn Jx rq) (jq : Raw.RunJ Jx rq) (p q : Nomm) (info : Option (Bell × Option Noun))
    (sup : Option Nomm) : RunGX nn Jx (callLM env true rp rq p q info sup) := by
  intro K0 b0 r0 goal region hg hd hj
  cases info with
  | none => exact kpa_callLIX kerfG env hJ ihp ihq jq p q sup hg hd region
  | some bk =>
    obtain ⟨b, key⟩ := bk
    exact kpa_callDMGX kerfG env hJ ihp ihq jq p q b key hg hd hj region

end arms

/-! ## The induction, with no hypothesis -/

/-- **Every run of `runLCM env true` on a nomm with no `%6` keeps `InvA`**,
for a goal with `FL` jumps that meets `GU`, and returns a `RN` result: no
hypothesis (track D's `kimidX_noSix` in place of the false `KIMid`). -/
theorem runGX_lcm (env : CallEnv) :
    ∀ (nm : Nomm), NoSixC nm → ∀ sup, RunGX nn (fun _ => True) (runLCM (S := S) (Map := Map) env true sup nm)
  | Nomm.cons p q, h, sup => (runGX_consG env (fun _ => trivial) (runGX_lcm env p h.1 sup) (runGX_lcm env q h.2 sup)
      (Raw.runJ_true _) p q).congr fun _ _ => rfl
  | Nomm.n0 ax, _, sup => runGX_n0 env sup ax
  | Nomm.n1 k, _, sup => runGX_n1 env sup k
  | Nomm.n2 p q info, h, sup => (runGX_n2G env (fun _ => trivial) (runGX_lcm env p h.1 sup) (runGX_lcm env q h.2 sup)
      (Raw.runJ_true _) p q info sup).congr fun _ _ => rfl
  | Nomm.n3 p, h, sup => (runGX_n3G (fun _ => trivial) (runGX_lcm env p h sup)).congr fun goal _ => by
      cases goal <;> rfl
  | Nomm.n4 p, h, sup => (runGX_n4G (fun _ => trivial) (runGX_lcm env p h sup)).congr fun goal _ => by
      cases goal <;> rfl
  | Nomm.n5 p q, h, sup => (runGX_n5G env (fun _ => trivial) (runGX_lcm env p h.1 sup) (runGX_lcm env q h.2 sup)
      (Raw.runJ_true _) p).congr fun _ _ => rfl
  | Nomm.n6 _ _ _, h, _ => h.elim
  | Nomm.n7 p q, h, sup => (runGX_n7G (runGX_lcm env p h.1 sup) (runGX_lcm env q h.2 (some p))
      (rs_runX (Raw.kimidX_noSix env) h.2 (some p)) (Raw.runJ_true _)).congr fun _ _ => rfl
  | Nomm.n10 a v q, h, sup => (runGX_n10G env (fun _ => trivial) (runGX_lcm env v h.1 sup) (runGX_lcm env q h.2 sup)
      (Raw.runJ_true _) a v q).congr fun _ _ => rfl
  | Nomm.n11s _ _ _, _, sup => fun K0 b0 r0 goal region _ _ _ => by simp only [runLCM, runLCG, runLCX]; exact KPA.fail
  | Nomm.n11d _ _ _ _, _, sup => fun K0 b0 r0 goal region _ _ _ => by simp only [runLCM, runLCG, runLCX]; exact KPA.fail
  | Nomm.n12 _ _, _, sup => fun K0 b0 r0 goal region _ _ _ => by simp only [runLCM, runLCG, runLCX]; exact KPA.fail
  | Nomm.mean _ _ _ _ _, _, sup => fun K0 b0 r0 goal region _ _ _ => by simp only [runLCM, runLCG, runLCX]; exact KPA.fail

/-! ## The top `+kerf` -/

/-- **The state the top `+kerf` leaves**: `InvA K` and a start block
without annotation, at any run `R` with track D's fact `KIMidX` on a class `C`
and `RunGX` on it (track H7: the hinted run is the instance `runLCH env snd
true`, `Jx = NoA`, `topKerfA_lch`). -/
theorem top_kerfAX {C : Nomm → Prop} {R : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)}
    (D : Raw.KIMidX S Map C R Jx) {nm : Nomm} (hn : C nm) (hR : RunGX nn Jx (R Option.none nm))
    {nex : NextL S} {g1 g2 : Comp.Gen Map} {o sub : Nat}
    (h1 : R Option.none nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1))
    (h2 : kerf nex g1 = some ((o, sub), g2)) : ∃ K, InvA nn K g2 ∧ FL K g2.bo o := by
  have hj : Raw.GoalJ Jx (CGoalL.done : CGoalL S) := fun j hj => absurd hj (by simp [Raw.goalJmps])
  obtain ⟨K1, hI1, X1, hR1⟩ := (hR (fun _ _ => False) 1 0 CGoalL.done [] trivial ⟨trivial, trivial⟩ hj).k _
    gen0 nex g1 invA_gen0 (by simp [gen0]) (XB.refl _ _ _) h1
  have hx := D.run nm Option.none hn CGoalL.done [] gen0 g1 nex hj trivial trivial h1
  have hdn : LzS (DN g1.re) nex.laz := Raw.lzS_dn_of_gxl hx.1
  have h0 : 0 < g1.bo := Nat.lt_of_lt_of_le (by simp [gen0]) X1.1
  obtain ⟨K2, hI2, -, hfo, -⟩ := (kerfG K1 g1.bo g1.re nex hR1.1 hR1.2.1 hR1.2.2 hdn).k K1 g1 (o, sub) g2 hI1 h0
    (XB.refl _ _ _) h2
  exact ⟨K2, hI2, hfo⟩

/-- **`TopKerfA` at `runLCM env true ~` on `NoSixC`** (track H2's form of
`top_kerfAX`). -/
theorem topKerfA_lcm (env : CallEnv) : TopKerfA S Map nn (runLCM env true Option.none) NoSixC :=
  fun nm hn _ _ _ _ _ h1 h2 => top_kerfAX (Raw.kimidX_noSix env) hn (runGX_lcm env nm hn Option.none) h1 h2

/-- **`GuardMonoC` on code with calls and no `%6`**, from the final pass
`StraightA` alone (no `KIMid`). -/
theorem guardMonoC_noSixX (hT : ∀ env, StraightA S Map true (runLCM env true Option.none) NoSixC) :
    GuardMonoC S Map NoSixM :=
  fun env _ _ _ _ hf hs => (guard_finishLUR (topKerfA_lcm env) (hT env) hf hs).imp_left (· rfl)

/-- **`EntryMono` on code with calls and no `%6`** from track D's two
leaves and `StraightA` (no `KIMid`). -/
theorem entryMono_noSixX (lib : Lib) (hO : OptInMono S Map NoSixM) (hR : ReadsInMono S Map NoSixM)
    (hT : ∀ env, StraightA S Map true (runLCM env true Option.none) NoSixC) : EntryMono S Map lib NoSixM :=
  entryMono_of lib hO hR (guardMonoC_noSixX hT)

end Glue
end SkaModel
end Formalization
