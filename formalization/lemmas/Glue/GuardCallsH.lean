import lemmas.Glue.GuardCallsX
import lemmas.Ska.RawInvCLKIMidH
import lemmas.Ska.CompNest

/-!
# `RunGX` at the hinted run (track H7, 2026-12-09)

The run invariant `InvA nn` of `Glue/GuardCallsX.lean` at the whole-subject hinted run
`runLCH env snd true` with no ring, from goals whose jumps pass nothing (`Jx = NoA`, which track D's
fact at that run, `kimidX_lch`, asks):

* the arms of `Glue/GuardCallsX.lean` over the case texts (`runLCH_eq_consG`, ...: `rfl`), the `%7` arm
  through `kimidX_lch`, the `%2` arm `callLM env true`;
* the hint arms: `kpa_pastIfL`, `kpa_lazyBound`, `rs_pastIfX` (`+past-if` keeps `GXL` and `LabUniq`,
  U's `kur_pastIfL`), **`runGX_n11sG`**, **`runGX_n11dG`**, **`runGX_n12G`**, **`runGX_meanH`** (both
  cases of `+mean-konst`); the hint blocks emit no jump argument;
* **`runGX_lch`**: every run on a nomm with no `%6` anywhere (`sixCount nm = 0`, hints included) keeps
  `InvA nn` at every `nn`, with no hypothesis beyond the ring;
* **`topKerfA_lch`**: `TopKerfA nn` at the hinted no-ring run on that class (`top_kerfAX` at
  `kimidX_lch`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map] {nn : Bool}
  {Jx : Jmp → Prop}

/-! ## `+past-if`, `+lazy-bound` -/

/-- **`+past-if`.** -/
theorem kpa_pastIfL {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (snd : Nomm → NeedOrd → Bool) {nex : NextL S}
    (h : RN K0 b0 r0 nex) (nom : Nomm) (region : List Nat) :
    KPA nn K0 b0 r0 RN (pastIfL snd nex nom region : CM Map (NextL S)) := by
  unfold pastIfL
  split
  · exact KPA.pure' fun K b r X => h.up X r
  · refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simpa [getJmps] using h.2.1)) (by simpa [getJmps] using h.1))
      fun o K1 bb1 r1 X1 ho => ?_
    refine KPA.bind' (kpa_setTag _ _) fun _ K2 bb2 r2 X2 _ => ?_
    refine KPA.pure' fun K b r X => ⟨(ho.up X2).up X, jok_jmp0 _, ?_⟩
    rcases hl : nex.laz with ⟨s, f, bd⟩
    have hz := h.2.2; rw [hl] at hz
    obtain ⟨hf, hb⟩ := lzL_parts hz
    have XX := X1.trans (X2.trans X)
    refine lzL_of_parts (fun e he => (hf e he).up XX) fun e he => ?_
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨(ho.up X2).up X, lzL_ofSure _ _⟩
    · exact (hb e he).up XX

/-- **`+lazy-bound`.** -/
theorem kpa_lazyBound {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {nex : NextL S} (h : RN K0 b0 r0 nex)
    (region : List Nat) : KPA nn K0 b0 r0 RN (lazyBound nex region : CM Map (NextL S)) := by
  unfold lazyBound
  refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simpa [getJmps] using h.2.1)) (by simpa [getJmps] using h.1))
    fun o K1 bb1 r1 X1 ho => ?_
  refine KPA.bind' (kpa_setTag _ _) fun _ K2 bb2 r2 X2 _ => ?_
  refine KPA.ite' _ (fun _ => KPA.pure' fun K b r X => ⟨(ho.up X2).up X, jok_jmp0 _, ?_⟩) fun _ => KPA.fail
  refine lzL_of_parts (fun e he => absurd he List.not_mem_nil) fun e he => ?_
  rcases List.mem_singleton.mp he with rfl
  exact ⟨(ho.up X2).up X, h.2.2.up (X1.trans (X2.trans X))⟩

/-- **`+past-if` keeps `GXL` and `LabUniq`** (U's `kur_pastIfL` at `noD`). -/
theorem rs_pastIfX (snd : Nomm → NeedOrd → Bool) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {nex : NextL S}
    (hx : Raw.GXL r0 nex.laz) (hu : Raw.LabUniq nex.laz) (hl : LzL (FL K0 b0) nex.laz) (nom : Nomm)
    (region : List Nat) :
    RSB (Map := Map) b0 r0 (fun r (n : NextL S) => Raw.GXL r n.laz ∧ Raw.LabUniq n.laz)
      (pastIfL snd nex nom region) := by
  intro g x g' hb hr e
  obtain ⟨le, -, c, ⟨u, -⟩, -⟩ := Raw.kur_pastIfL Raw.dAx_noD snd nex nom region g x g' (ll_of hl hu hb) e
  have G := Raw.gxl_up hx hr
  exact ⟨Raw.gx_of_count G.1 G.2 le (Raw.cnt_ofNoD c), u⟩

/-- `+simple-next` then `+past-if`, with `GU`'s parts of the result, handed to the rest. -/
theorem kpa_nextPastIf (snd : Nomm → NeedOrd → Bool) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {goal : CGoalL S}
    (hg : GFL K0 b0 goal) (hd : GU r0 goal) (q : Nomm) (region : List Nat) {β : Type}
    {Q : (Nat → Nat → Prop) → Nat → Nat → β → Prop} {k : NextL S → CM Map β}
    (hk : ∀ n K b r, XB K0 b0 r0 K b r → RN K b r n ∧ (Raw.GXL r n.laz ∧ Raw.LabUniq n.laz) → KPA nn K b r Q (k n)) :
    KPA nn K0 b0 r0 Q (do
      let nex ← simpleNextL goal
      let nex ← pastIfL snd nex q region
      k nex : CM Map β) :=
  KPA.bind' (kpa_simpleNextLGX hg hd) fun nex K1 b1 r1 X1 hn =>
    KPA.bind' (KPA.andRB (kpa_pastIfL snd ⟨hn.1, hn.2.1, hn.2.2.1⟩ q region)
      (rs_pastIfX snd hn.2.2.2.1 hn.2.2.2.2 hn.2.2.1 q region)) fun n2 K2 b2 r2 X2 h2 =>
        hk n2 K2 b2 r2 (X1.trans X2) h2

/-- The hint body: the epilogue block (one op, a hop to `nex`), the run of `q` toward it, `+lazy-bound`, the
prologue block, handed to the rest (`%11` static and dynamic, `%mean`). -/
theorem kpa_hintBody (hJ : ∀ o, Jx (jmp0 o)) {rq : CGoalL S → List Nat → CM Map (NextL S)} (ihq : RunGX nn Jx rq)
    {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {nex : NextL S} (hn : RN K0 b0 r0 nex)
    (hd : Raw.GXL r0 nex.laz ∧ Raw.LabUniq nex.laz) (pe pp : Pole) (hpe : splitReg pe = Option.none)
    (hpp : splitReg pp = Option.none) (region : List Nat) {β : Type}
    {Q : (Nat → Nat → Prop) → Nat → Nat → β → Prop} {k : NextL S → Nat → CM Map β}
    (hk : ∀ n o K b r, XB K0 b0 r0 K b r → LzL (FL K b) n.laz → FL K b o → KPA nn K b r Q (k n o)) :
    KPA nn K0 b0 r0 Q (do
      let epil ← emit ⟨[], [pe], Termin.hop nex.th⟩
      let nexFol1 ← rq (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← lazyBound nexFol1 region
      let prol ← emit ⟨[], [pp], Termin.hop nexFol2.th⟩
      k nexFol2 prol : CM Map β) := by
  refine KPA.bind' (KPA.emit' (blockOK_one _ _ _ hpe (by simpa [getJmps] using hn.2.1))
    (by simpa [getJmps] using hn.1)) fun epil K3 b3 r3 X3 he => ?_
  refine KPA.bind' (ihq _ _ _ _ _ (gfl_next he (jok_jmp0 _) (hn.2.2.up X3)) ⟨Raw.gxl_up hd.1 X3.2.1, hd.2⟩
    (Raw.goalJ_next (hJ _))) fun n3 K4 b4 r4 X4 h3 => ?_
  refine KPA.bind' (kpa_lazyBound h3 region) fun n4 K5 b5 r5 X5 h4 => ?_
  refine KPA.bind' (KPA.emit' (blockOK_one _ _ _ hpp (by simpa [getJmps] using h4.2.1))
    (by simpa [getJmps] using h4.1)) fun prol K6 b6 r6 X6 hp => ?_
  exact hk n4 prol K6 b6 r6 (X3.trans (X4.trans (X5.trans X6))) (h4.2.2.up X6) hp

/-! ## The hint arms -/

section arms

variable (env : CallEnv)

theorem runGX_n11sG (hJ : ∀ o, Jx (jmp0 o)) {rq : CGoalL S → List Nat → CM Map (NextL S)} (ihq : RunGX nn Jx rq)
    (snd : Nomm → NeedOrd → Bool) (tag : Nat) (q : Nomm) (body : Noun) :
    RunGX nn Jx (Raw.n11sG (fun m => m) snd rq tag q body) := by
  intro K0 b0 r0 goal region hg hd hj
  simp only [Raw.n11sG]
  refine KPA.ite' _ (fun _ => ihq _ _ _ _ _ hg hd hj) fun _ => ?_
  refine kpa_nextPastIf snd hg hd q region fun nex K1 b1 r1 X1 h1 => ?_
  refine kpa_hintBody hJ ihq h1.1 h1.2 _ _ rfl rfl region fun n o K b r X hl ho => ?_
  exact KPA.pure' fun K' b' r' X' => ⟨ho.up X', jok_jmp0 _, hl.up X'⟩

/-- The dynamic hint's text after `+simple-next`, `+past-if` (with the token register), at a hint body
`pe`/`pp` of the token. -/
theorem kpa_hintDyn (hJ : ∀ o, Jx (jmp0 o)) {rh rq : CGoalL S → List Nat → CM Map (NextL S)} (ihh : RunGX nn Jx rh)
    (ihq : RunGX nn Jx rq) {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {nex : NextL S} (hn : RN K0 b0 r0 nex)
    (hd : Raw.GXL r0 nex.laz ∧ Raw.LabUniq nex.laz) (pe pp : Nat → Pole) (hpe : ∀ t, splitReg (pe t) = Option.none)
    (hpp : ∀ t, splitReg (pp t) = Option.none) (region : List Nat) :
    KPA nn K0 b0 r0 RN (do
      let toke ← re
      let epil ← emit ⟨[], [pe toke], Termin.hop nex.th⟩
      let nexFol1 ← rq (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← lazyBound nexFol1 region
      let prol ← emit ⟨[], [pp toke], Termin.hop nexFol2.th⟩
      let nexToke ← rh (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      copyL nexToke nexFol2.laz : CM Map (NextL S)) := by
  refine KPA.bind' KPA.re' fun toke K1 b1 r1 X1 ht => ?_
  refine kpa_hintBody hJ ihq (hn.up X1 r1) ⟨Raw.gxl_up hd.1 X1.2.1, hd.2⟩ _ _ (hpe toke) (hpp toke) region
    fun n o K b r X hl ho => ?_
  refine KPA.bind' (ihh _ _ _ _ _ (gfl_next ho (jok_jmp0 _) (lzL_ofSure _ _)) (gu_reg (lt_up ht.2 X))
    (Raw.goalJ_next (hJ _))) fun n5 K5 b5 r5 X5 h5 => ?_
  exact kpa_copyL h5 (hl.up X5)

theorem runGX_n11dG (hJ : ∀ o, Jx (jmp0 o)) {rh rq : CGoalL S → List Nat → CM Map (NextL S)} (ihh : RunGX nn Jx rh)
    (ihq : RunGX nn Jx rq) (jq : Raw.RunJ Jx rq) (snd : Nomm → NeedOrd → Bool) (tag : Nat) (h q : Nomm)
    (body : Noun) : RunGX nn Jx (Raw.n11dG (fun m => m) env.cod snd rh rq tag h q body) := by
  intro K0 b0 r0 goal region hg hd hj
  simp only [Raw.n11dG]
  refine KPA.ite' _ (fun _ => ?_) fun _ => ?_
  · refine KPA.bind' (KPA.andRB (ihq _ _ _ _ _ hg hd hj) (rsJ_run jq hj region)) fun n1 K1 b1 r1 X1 h1 => ?_
    refine KPA.ite' _ (fun _ => KPA.pure' fun K b r X => h1.1.up X r) fun _ => ?_
    refine KPA.bind' (KPA.andRB (kpa_pastL env.cod h1.1 h region) (rsJ_pastL hJ env.cod h1.2 h region))
      fun n2 K2 b2 r2 X2 h2 => ?_
    refine KPA.bind' (ihh _ _ _ _ _ (gfl_next h2.1.1 h2.1.2.1 (lzL_ofSure _ _)) (gu_bunt _) (Raw.goalJ_next h2.2))
      fun n3 K3 b3 r3 X3 h3 => ?_
    exact kpa_copyL h3 (h2.1.2.2.up X3)
  · exact kpa_nextPastIf snd hg hd q region fun nex K1 b1 r1 X1 h1 =>
      kpa_hintDyn hJ ihh ihq h1.1 h1.2 _ _ (fun _ => rfl) (fun _ => rfl) region

theorem runGX_n12G (hJ : ∀ o, Jx (jmp0 o)) {rp rq : CGoalL S → List Nat → CM Map (NextL S)} (ihp : RunGX nn Jx rp)
    (ihq : RunGX nn Jx rq) (jq : Raw.RunJ Jx rq) (p : Nomm) :
    RunGX nn Jx (Raw.n12G (fun m => m) env.cod kerf rp rq p) := by
  intro K0 b0 r0 goal region hg hd hj
  simp only [Raw.n12G]
  refine KPA.bind' (kpa_simpleNextLG hg hd.gd) fun nex K1 b1 r1 X1 hn => ?_
  refine KPA.bind' (kerfG K1 b1 r1 nex hn.1 hn.2.1 hn.2.2.1 hn.2.2.2) fun op K2 b2 r2 X2 hop => ?_
  rcases op with ⟨out, pro⟩
  refine KPA.bind' KPA.re' fun rPath K3 b3 r3 X3 hP => ?_
  refine KPA.bind' KPA.re' fun rRef K4 b4 r4 X4 hR => ?_
  refine KPA.bind' (KPA.emit' (blockOK_one _ _ _ rfl (by simp [getJmps, jok_jmp0])) ?_) fun o K5 b5 r5 X5 ho => ?_
  · intro j hj; simp only [getJmps, List.mem_singleton] at hj; subst hj; exact (hop.1.up X3).up X4
  refine kpa_runPastJ hJ env.cod ihq jq (gfl_next ho (jok_jmp0 _) (lzL_ofSure _ _))
    (gu_reg (lt_up (lt_up hP.2 X4) X5)) (Raw.goalJ_next (hJ _)) p region fun n2 K7 b7 r7 X7 h2 => ?_
  refine KPA.bind' (ihp _ _ _ _ _ (gfl_next h2.1.1 h2.1.2.1 (lzL_ofSure _ _)) (gu_reg (lt_up (lt_up hR.2 X5) X7))
    (Raw.goalJ_next h2.2)) fun n3 K8 b8 r8 X8 h3 => ?_
  exact kpa_copyL h3 (h2.1.2.2.up X8)

/-- **`%mean` at the hinted run with `mono` `&`**: with no constant the dynamic hint's text at `%mean`
(`runGX_n11dG`); with one the static body and the trap run with no need. -/
theorem runGX_meanH (hJ : ∀ o, Jx (jmp0 o)) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) {p q : Nomm}
    (ihp : RunGX nn Jx (runLCH (S := S) (Map := Map) env snd true sup p))
    (ihq : RunGX nn Jx (runLCH (S := S) (Map := Map) env snd true sup q))
    (jq : Raw.RunJ Jx (runLCH (S := S) (Map := Map) env snd true sup q)) (b : Bell) (body : Noun) (k : Option Noun) :
    RunGX nn Jx (runLCH (S := S) (Map := Map) env snd true sup (Nomm.mean p b q body k)) := by
  intro K0 b0 r0 goal region hg hd hj
  cases hk : meanKonst env b k with
  | none =>
    have e : (runLCH (S := S) (Map := Map) env snd true sup (Nomm.mean p b q body k) goal region) =
        Raw.n11dG (fun m => m) env.cod snd (runLCH env snd true sup p) (runLCH env snd true sup q) Tag.mean p q body
          goal region := by
      have hdy : hintDynamic Tag.mean = true := by decide
      simp only [runLCH, runLCHG, runLCX, hk, Raw.n11dG, hdy, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [e]
    exact runGX_n11dG env hJ ihp ihq jq snd Tag.mean p q body K0 b0 r0 goal region hg hd hj
  | some n =>
    simp only [runLCH, runLCHG, runLCX, hk]
    refine KPA.bind' (P := fun _ _ _ (x : Need) => x = Need.none) (by rw [needOrdAllocRegs]; exact KPA.pure' fun _ _ _ _ => rfl)
      fun subNed K1 b1 r1 X1 hs => ?_
    subst hs
    refine kpa_nextPastIf snd (hg.up X1) (hd.up X1.2.1) q region fun nex K2 b2 r2 X2 h2 => ?_
    refine kpa_hintBody hJ ihq h2.1 h2.2 _ _ rfl rfl region fun n o K b r X hl ho => ?_
    refine KPA.ite' _ (fun _ => KPA.fail) fun _ => ?_
    refine KPA.bind' (ihp _ _ _ _ _ (gfl_next ho (jok_jmp0 _) (lzL_ofSure _ _)) (gu_bunt _)
      (Raw.goalJ_next (hJ _))) fun n5 K5 b5 r5 X5 h5 => ?_
    exact kpa_copyL h5 (hl.up X5)

end arms

/-! ## The case `%6` for a goal that is not `%next` -/

/-- An `Option` as a step: the state unchanged, the value meets `Q`. -/
theorem kpa_liftO {α : Type} {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {x : Option α} {Q : α → Prop}
    (h : ∀ a, x = some a → Q a) : KPA nn K0 b0 r0 (fun _ _ _ a => Q a) (liftO x : CM Map α) := by
  constructor
  intro K g a g' hI h0 hX e
  unfold liftO at e
  obtain ⟨a', ha, e⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨K, hI, XB.refl _ _ _, h _ ha⟩

/-- **`+past-fork` of the two branches' needs** keeps `FL` labels and `DN` needs. -/
theorem pastFork_two_ok {cod : Bell → Option Bool} {p : Nomm} {K : Nat → Nat → Prop} {b r y n : Nat}
    {l0 l1 lw : Lazy S} (h : pastFork cod (mk Sure.bunt [((y, l0), (n, l1))] []) p = some lw) (fy : FL K b y)
    (fn : FL K b n) (a0 : LzL (FL K b) l0) (a1 : LzL (FL K b) l1) (s0 : LzS (DN r) l0) (s1 : LzS (DN r) l1) :
    LzL (FL K b) lw ∧ LzS (DN r) lw := by
  have nb : ∀ (o : Nat) (l : Lazy S), FL K b o → LzL (FL K b) l → LzL (FL K b) (mk Sure.bunt [] [(o, l)]) :=
    fun o l ho hl => lzL_of_parts (fun e he => absurd he List.not_mem_nil) fun e he => by
      rcases List.mem_singleton.mp he with rfl; exact ⟨ho, hl⟩
  have sb' : ∀ (o : Nat) (l : Lazy S), LzS (DN r) l → LzS (DN r) (mk Sure.bunt [] [(o, l)]) :=
    fun o l hl => LzS.mk (dn_bunt r) (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      fun e he => by rcases List.mem_singleton.mp he with rfl; exact hl
  unfold pastFork at h
  split at h
  · cases h
  · cases h
    refine ⟨lzL_of_parts (fun e he => ?_) fun e he => absurd he List.not_mem_nil,
      LzS.mk (dn_bunt r) (fun e he => ?_) (fun e he => ?_) fun e he => absurd he List.not_mem_nil⟩
    · rcases List.mem_singleton.mp he with rfl; exact ⟨fy, a0, fn, a1⟩
    · rcases List.mem_singleton.mp he with rfl; exact s0
    · rcases List.mem_singleton.mp he with rfl; exact s1
  · cases h
    simp only [sure_mk, fork_mk, bond_mk, List.map_cons, List.map_nil]
    refine ⟨lzL_of_parts (fun e he => ?_) fun e he => absurd he List.not_mem_nil,
      LzS.mk (dn_bunt r) (fun e he => ?_) (fun e he => ?_) fun e he => absurd he List.not_mem_nil⟩
    · rcases List.mem_singleton.mp he with rfl; exact ⟨fy, nb y l0 fy a0, fn, nb n l1 fn a1⟩
    · rcases List.mem_singleton.mp he with rfl; exact sb' y l0 s0
    · rcases List.mem_singleton.mp he with rfl; exact sb' n l1 s1

/-- **`+lazy-shut`.** -/
theorem kpa_lazyShut {K0 : Nat → Nat → Prop} {b0 r0 : Nat} (o : Nat) (laz : Lazy S) (ho : FL K0 b0 o)
    (hl : LzL (FL K0 b0) laz) (hs : LzS (DN r0) laz) :
    KPA nn K0 b0 r0 (fun K b _ (l : Lazy S) => LzL (FL K b) l) (lazyShut o laz : CM Map (Lazy S)) := by
  unfold lazyShut
  refine KPA.ite' _ (fun _ => KPA.pure' fun K b r X => hl.up X) fun _ => ?_
  exact KPA.bind' (kpa_kern o laz ho hl hs) fun _ _ _ _ _ _ => KPA.pure' fun _ _ _ _ => lzL_ofSure _ _

/-- **The `%6` tail for `%pick`** (`finM`: `+copy`, or a hop, `+lazy-shut` and `+copy`). -/
theorem kpa_finM {K0 : Nat → Nat → Prop} {b0 r0 : Nat} {nexCond : NextL S} {lazy : Lazy S}
    (h1 : RN K0 b0 r0 nexCond) (hl : LzL (FL K0 b0) lazy) (hs : LzS (DN r0) lazy) :
    KPA nn K0 b0 r0 RN (Raw.finM nexCond lazy : CM Map (NextL S)) := by
  unfold Raw.finM
  refine KPA.ite' _ (fun _ => kpa_copyL h1 hl) fun _ => ?_
  refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simpa [getJmps] using h1.2.1)) (by simpa [getJmps] using h1.1))
    fun o K1 b1 r1 X1 ho => ?_
  refine KPA.bind' (kpa_lazyShut o lazy ho (hl.up X1) (hs.upD X1.2.1)) fun l K2 b2 r2 X2 hl2 => ?_
  exact kpa_copyL ⟨ho.up X2, jok_jmp0 _, h1.2.2.up (X1.trans X2)⟩ hl2

section six
variable (env : CallEnv)

/-- **The case `%6` for a goal that is not `%next`** (the text `n6G` at `finM`): both branches toward the
goal, their hops, `+past-fork`, the test toward `%pick`, the tail.  Every block it emits passes nothing. -/
theorem runGX_n6G (hJ : ∀ o, Jx (jmp0 o)) {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)}
    (ihp : RunGX nn Jx rp) (ihq : RunGX nn Jx rq) (ihr : RunGX nn Jx rr) (dq : RunRX Jx rq) (dr : RunRX Jx rr)
    (p : Nomm) : RunGX nn Jx (Raw.n6G (fun m => m) env.cod Raw.finM rp rq rr p) := by
  intro K0 b0 r0 goal region hg hd hj
  simp only [Raw.n6G]
  refine KPA.bind' (KPA.andRB (ihr _ _ _ _ _ hg hd hj) (dr _ _ _ _ _ hg hd hj)) fun n1 K1 b1 r1 X1 h1 => ?_
  refine KPA.bind' (KPA.andRB (ihq _ _ _ _ _ (hg.up X1) (hd.up X1.2.1) hj) (dq _ _ _ _ _ (hg.up X1) (hd.up X1.2.1) hj))
    fun n0 K2 b2 r2 X2 h0 => ?_
  refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simpa [getJmps] using h0.1.2.1)) (by simpa [getJmps] using h0.1.1))
    fun yes K3 b3 r3 X3 hy => ?_
  refine KPA.bind' (KPA.emit' (blockOK_nil _ _ (by simpa [getJmps] using h1.1.2.1))
    (by simpa [getJmps] using (h1.1.1.up X2).up X3)) fun nuh K4 b4 r4 X4 hn => ?_
  refine KPA.bind' (kpa_setTag _ _) fun _ K5 b5 r5 X5 _ => ?_
  refine KPA.bind' (kpa_setTag _ _) fun _ K6 b6 r6 X6 _ => ?_
  refine KPA.ite' _ (fun _ => KPA.fail) fun _ => KPA.ite' _ (fun _ => KPA.fail) fun _ => ?_
  have X46 := X4.trans (X5.trans X6)
  have X36 := X3.trans X46
  refine KPA.bind' (kpa_liftO (Q := fun l => LzL (FL K6 b6) l ∧ LzS (DN r6) l) fun lw hw =>
    pastFork_two_ok hw (hy.up X46) (hn.up (X5.trans X6)) (h0.1.2.2.up X36) (h1.1.2.2.up (X2.trans X36))
      ((Raw.lzS_dn_of_gxl h0.2.1).upD X36.2.1) ((Raw.lzS_dn_of_gxl h1.2.1).upD (X2.trans X36).2.1))
    fun lazy K7 b7 r7 X7 hl => ?_
  have hjp : Raw.GoalJ Jx (CGoalL.pick (jmp0 yes) (jmp0 nuh) : CGoalL S) := by
    intro j hj; simp only [Raw.goalJmps, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> exact hJ _
  refine KPA.bind' (ihp _ _ _ _ _ ⟨(hy.up X46).up X7, jok_jmp0 _, (hn.up (X5.trans X6)).up X7, jok_jmp0 _⟩
    ⟨trivial, trivial⟩ hjp) fun nc K8 b8 r8 X8 hc => ?_
  exact kpa_finM hc (hl.1.up (X7.trans X8)) (hl.2.upD (X7.trans X8).2.1)

end six

/-! ## The `%6` arm for a goal `%next`: the named premise -/

/-- **The `%6` arm for a goal `%next` keeps `InvA nn`** (`sixNextLC`: `+leap`, `+kerf`, `+fork` with the
lazy forks' `brz` re-tests and `+insert-hop`, `+sect` with its threading of the join's parameters,
`+past-fork`, `+lazy-shut`), given that the runs of its three parts do: the one open part of `runGX_lch`
(track H7, S, OPEN; its consequence `TopKerfA false` is EXECUTED at the 793 threading nomms,
`checks/Glue/MonoLeavesTopKerfCheck.lean`). -/
def SixNextA (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map]
    (nn : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (p q r : Nomm) : Prop :=
  ∀ sup, RunGX nn Raw.NoA (runLCH (S := S) (Map := Map) env snd true sup p) →
    RunGX nn Raw.NoA (runLCH (S := S) (Map := Map) env snd true sup q) →
    RunGX nn Raw.NoA (runLCH (S := S) (Map := Map) env snd true sup r) →
    ∀ (K0 : Nat → Nat → Prop) b0 r0 (laz : Lazy S) (th : Jmp) region, GFL K0 b0 (CGoalL.next laz th) →
      GU r0 (CGoalL.next laz th) → Raw.NoA th →
      KPA nn K0 b0 r0 RN (runLCH (S := S) (Map := Map) env snd true sup (Nomm.n6 p q r) (CGoalL.next laz th) region)

/-- **`P` at every `%6` of a nomm** (the three parts of each). -/
def SixAll (P : Nomm → Nomm → Nomm → Prop) : Nomm → Prop
  | Nomm.cons p q => SixAll P p ∧ SixAll P q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q _ => SixAll P p ∧ SixAll P q
  | Nomm.n3 p => SixAll P p
  | Nomm.n4 p => SixAll P p
  | Nomm.n5 p q => SixAll P p ∧ SixAll P q
  | Nomm.n6 p q r => P p q r ∧ SixAll P p ∧ SixAll P q ∧ SixAll P r
  | Nomm.n7 p q => SixAll P p ∧ SixAll P q
  | Nomm.n10 _ v q => SixAll P v ∧ SixAll P q
  | Nomm.n11s _ q _ => SixAll P q
  | Nomm.n11d _ h q _ => SixAll P h ∧ SixAll P q
  | Nomm.n12 p q => SixAll P p ∧ SixAll P q
  | Nomm.mean p _ q _ _ => SixAll P p ∧ SixAll P q

/-- On a nomm with no `%6`, `SixAll` is empty. -/
theorem sixAll_of_count (P : Nomm → Nomm → Nomm → Prop) : ∀ nm, sixCount nm = 0 → SixAll P nm
  | Nomm.cons p q, h | Nomm.n2 p q _, h | Nomm.n5 p q, h | Nomm.n7 p q, h | Nomm.n10 _ p q, h
  | Nomm.n11d _ p q _, h | Nomm.n12 p q, h | Nomm.mean p _ q _ _, h => by
    simp only [sixCount] at h
    exact ⟨sixAll_of_count P p (by omega), sixAll_of_count P q (by omega)⟩
  | Nomm.n0 _, _ | Nomm.n1 _, _ => trivial
  | Nomm.n3 p, h | Nomm.n4 p, h | Nomm.n11s _ p _, h => by
    simp only [sixCount] at h
    exact sixAll_of_count P p h
  | Nomm.n6 _ _ _, h => by simp only [sixCount] at h; omega

/-- `SixAll` of a premise that holds everywhere. -/
theorem sixAll_of (P : Nomm → Nomm → Nomm → Prop) (hP : ∀ p q r, P p q r) : ∀ nm, SixAll P nm
  | Nomm.cons p q | Nomm.n2 p q _ | Nomm.n5 p q | Nomm.n7 p q | Nomm.n10 _ p q | Nomm.n11d _ p q _
  | Nomm.n12 p q | Nomm.mean p _ q _ _ => ⟨sixAll_of P hP p, sixAll_of P hP q⟩
  | Nomm.n0 _ | Nomm.n1 _ => trivial
  | Nomm.n3 p | Nomm.n4 p | Nomm.n11s _ p _ => sixAll_of P hP p
  | Nomm.n6 p q r => ⟨hP p q r, sixAll_of P hP p, sixAll_of P hP q, sixAll_of P hP r⟩

/-! ## The induction at the hinted run -/

theorem noA_jmp0 (o : Nat) : Raw.NoA (jmp0 o) := rfl

/-- **Every run of the whole-subject hinted run with no ring keeps `InvA nn`** (any `nn`), for a goal with
`FL` jumps that meets `GU` and passes nothing, and returns `RN`, on every nomm whose `%6` meet the
premise `SixNextA` (no hypothesis at all on a nomm with no `%6`, hints included: `sixAll_of_count`). -/
theorem runGX_lch (env : CallEnv) (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm), SixAll (SixNextA S Map nn env snd) nm → ∀ sup,
      RunGX nn Raw.NoA (runLCH (S := S) (Map := Map) env snd true sup nm)
  | Nomm.cons p q, h, sup =>
    (runGX_consG env noA_jmp0 (runGX_lch env hr snd p h.1 sup) (runGX_lch env hr snd q h.2 sup)
      (Raw.runJ_runLCH env hr snd true q sup) p q).congr fun goal region => Raw.runLCH_eq_consG env snd sup region true p q goal
  | Nomm.n0 ax, _, sup => (runGX_n0 env sup ax).congr fun goal region =>
      Comp.runLCH_eq env snd true (Nomm.n0 ax) rfl sup goal region
  | Nomm.n1 k, _, sup => (runGX_n1 env sup k).congr fun goal region =>
      Comp.runLCH_eq env snd true (Nomm.n1 k) rfl sup goal region
  | Nomm.n2 p q info, h, sup =>
    (runGX_n2G env noA_jmp0 (runGX_lch env hr snd p h.1 sup) (runGX_lch env hr snd q h.2 sup)
      (Raw.runJ_runLCH env hr snd true q sup) p q info sup).congr fun _ _ => rfl
  | Nomm.n3 p, h, sup => (runGX_n3G noA_jmp0 (runGX_lch env hr snd p h sup)).congr fun goal region =>
      Raw.runLCH_eq_n3G env snd sup region true p goal
  | Nomm.n4 p, h, sup => (runGX_n4G noA_jmp0 (runGX_lch env hr snd p h sup)).congr fun goal region =>
      Raw.runLCH_eq_n4G env snd sup region true p goal
  | Nomm.n5 p q, h, sup =>
    (runGX_n5G env noA_jmp0 (runGX_lch env hr snd p h.1 sup) (runGX_lch env hr snd q h.2 sup)
      (Raw.runJ_runLCH env hr snd true q sup) p).congr fun goal region => Raw.runLCH_eq_n5G env snd sup region true p q goal
  | Nomm.n6 p q r, h, sup => by
    have ihp := runGX_lch env hr snd p h.2.1 sup
    have ihq := runGX_lch env hr snd q h.2.2.1 sup
    have ihr := runGX_lch env hr snd r h.2.2.2 sup
    intro K0 b0 r0 goal region hg hd hj
    cases goal with
    | next laz th => exact h.1 sup ihp ihq ihr K0 b0 r0 laz th region hg hd (hj th (List.mem_singleton_self _))
    | pick z o =>
      rw [Raw.runLCH_eq_n6G env snd sup region true p q r _ (fun _ _ h => by cases h)]
      exact runGX_n6G env noA_jmp0 ihp ihq ihr (rs_runX (Raw.kimidX_lch env hr snd) trivial sup)
        (rs_runX (Raw.kimidX_lch env hr snd) trivial sup) p K0 b0 r0 _ region hg hd hj
    | done =>
      rw [Raw.runLCH_eq_n6G env snd sup region true p q r _ (fun _ _ h => by cases h)]
      exact runGX_n6G env noA_jmp0 ihp ihq ihr (rs_runX (Raw.kimidX_lch env hr snd) trivial sup)
        (rs_runX (Raw.kimidX_lch env hr snd) trivial sup) p K0 b0 r0 _ region hg hd hj
  | Nomm.n7 p q, h, sup =>
    (runGX_n7G (runGX_lch env hr snd p h.1 sup) (runGX_lch env hr snd q h.2 (some p))
      (rs_runX (Raw.kimidX_lch env hr snd) trivial (some p)) (Raw.runJ_runLCH env hr snd true q (some p))).congr
      fun _ _ => rfl
  | Nomm.n10 a v q, h, sup =>
    (runGX_n10G env noA_jmp0 (runGX_lch env hr snd v h.1 sup) (runGX_lch env hr snd q h.2 sup)
      (Raw.runJ_runLCH env hr snd true v sup) a v q).congr fun goal region =>
        Raw.runLCH_eq_n10G env snd sup region true a v q goal
  | Nomm.n11s tag q body, h, sup =>
    (runGX_n11sG noA_jmp0 (runGX_lch env hr snd q h sup) snd tag q body).congr fun goal region =>
      Raw.runLCH_eq_n11sG env snd sup region true tag q body goal
  | Nomm.n11d tag hh q body, h, sup =>
    (runGX_n11dG env noA_jmp0 (runGX_lch env hr snd hh h.1 sup) (runGX_lch env hr snd q h.2 sup)
      (Raw.runJ_runLCH env hr snd true q sup) snd tag hh q body).congr fun goal region =>
        Raw.runLCH_eq_n11dG env snd sup region true tag hh q body goal
  | Nomm.n12 p q, h, sup =>
    (runGX_n12G env noA_jmp0 (runGX_lch env hr snd p h.1 sup) (runGX_lch env hr snd q h.2 sup)
      (Raw.runJ_runLCH env hr snd true q sup) p).congr fun goal region => Raw.runLCH_eq_n12G env snd sup region true p q goal
  | Nomm.mean p b q body k, h, sup =>
    runGX_meanH env noA_jmp0 snd sup (runGX_lch env hr snd p h.1 sup) (runGX_lch env hr snd q h.2 sup)
      (Raw.runJ_runLCH env hr snd true q sup) b body k

/-- **`TopKerfA nn` at the whole-subject hinted run with no ring**, at every `nn` and `snd`, on every nomm
whose `%6` meet `SixNextA` (`top_kerfAX` at `kimidX_lch` and `runGX_lch`); on the nomms with no `%6` (hints
included) with no hypothesis (`sixAll_of_count`). -/
theorem topKerfA_lch (env : CallEnv) (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool) :
    TopKerfA S Map nn (runLCH env snd true Option.none) (SixAll (SixNextA S Map nn env snd)) :=
  fun _ hn _ _ _ _ _ h1 h2 =>
    top_kerfAX (Raw.kimidX_lch env hr snd) trivial (runGX_lch env hr snd _ hn Option.none) h1 h2

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.RunGX
open Formalization SkaModel Glue in
#check @Glue.RunGX.congr
open Formalization SkaModel Glue in
#check @Glue.RunRX
open Formalization SkaModel Glue in
#check @Glue.rs_runX
open Formalization SkaModel Glue in
#check @Glue.rsJ_run
open Formalization SkaModel Glue in
#check @Glue.rsJ_pastL
open Formalization SkaModel Glue in
#check @Glue.kpa_runPastJ
open Formalization SkaModel Glue in
#check @Glue.kpa_callTailGX
open Formalization SkaModel Glue in
#check @Glue.kpa_callDMGX
open Formalization SkaModel Glue in
#check @Glue.kpa_callLIX
open Formalization SkaModel Glue in
#check @Glue.runGX_n3G
open Formalization SkaModel Glue in
#check @Glue.runGX_n4G
open Formalization SkaModel Glue in
#check @Glue.kpa_twoRegsX
open Formalization SkaModel Glue in
#check @Glue.runGX_n5G
open Formalization SkaModel Glue in
#check @Glue.runGX_n7G
open Formalization SkaModel Glue in
#check @Glue.runGX_consG
open Formalization SkaModel Glue in
#check @Glue.runGX_n10G
open Formalization SkaModel Glue in
#check @Glue.runGX_n2G
open Formalization SkaModel Glue in
#check @Glue.runGX_lcm
open Formalization SkaModel Glue in
#check @Glue.top_kerfAX
open Formalization SkaModel Glue in
#check @Glue.topKerfA_lcm
open Formalization SkaModel Glue in
#check @Glue.kpa_pastIfL
open Formalization SkaModel Glue in
#check @Glue.kpa_lazyBound
open Formalization SkaModel Glue in
#check @Glue.rs_pastIfX
open Formalization SkaModel Glue in
#check @Glue.kpa_nextPastIf
open Formalization SkaModel Glue in
#check @Glue.kpa_hintBody
open Formalization SkaModel Glue in
#check @Glue.runGX_n11sG
open Formalization SkaModel Glue in
#check @Glue.kpa_hintDyn
open Formalization SkaModel Glue in
#check @Glue.runGX_n11dG
open Formalization SkaModel Glue in
#check @Glue.runGX_n12G
open Formalization SkaModel Glue in
#check @Glue.runGX_meanH
open Formalization SkaModel Glue in
#check @Glue.noA_jmp0
open Formalization SkaModel Glue in
#check @Glue.runGX_lch
open Formalization SkaModel Glue in
#check @Glue.topKerfA_lch
open Formalization SkaModel Glue in
#print axioms Glue.runGX_lch
open Formalization SkaModel Glue in
#print axioms Glue.topKerfA_lch
open Formalization SkaModel Glue in
#print axioms Glue.topKerfA_lcm
open Formalization SkaModel Glue in
#check @Glue.kpa_liftO
open Formalization SkaModel Glue in
#check @Glue.kpa_liftO
open Formalization SkaModel Glue in
#check @Glue.pastFork_two_ok
open Formalization SkaModel Glue in
#check @Glue.kpa_lazyShut
open Formalization SkaModel Glue in
#check @Glue.kpa_finM
open Formalization SkaModel Glue in
#check @Glue.runGX_n6G
open Formalization SkaModel Glue in
#check @Glue.SixNextA
open Formalization SkaModel Glue in
#check @Glue.SixAll
open Formalization SkaModel Glue in
#check @Glue.sixAll_of_count
open Formalization SkaModel Glue in
#check @Glue.sixAll_of
