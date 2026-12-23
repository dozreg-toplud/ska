import lemmas.Link.CacheForm
import lemmas.Link.Drv.Class
import lemmas.Run.Model.Ska.SccLoopSoft2

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The read of a callee's need in the walk, as a bind (track DRV, run four; owed to track PIL)

The model of `+run` reads the need of a callee (`+callee-need`) at two sites, each by a `match`:

* `callLS` (`lemmas/Run/Model/Ska/SccLoopSoft.lean`), the direct call with no memo key behind the drop test:
  `match key, env.need b with | none, some bNed => .. | .. | none, none => fun _ => none`;
* the case `%mean` of `runLCS2` (`SccLoopSoft2.lean`), with no constant of `+mean-konst`:
  `match (match konst with | some _ => some NeedOrd.none | none => env.need b) with | none => .. | some bNed => ..`.

The link of the trap of `+run` in the growing form composes a branch along the BINDS of the model's text
(`armGrow_bind`), with the read of the need as the front part of a bind (`readM fun e => (env e).need b`, whose
monotony is `RunLaws.monoNeed`).  The two equations here restate each site as that bind: the model's text on the
left, the read in the lambda of `RunLaws.monoNeed` (`fun s => (env.need b).map fun v => (v, s)`) bound to the rest
of the branch on the right.  The rest of the branch is the model's text word for word.

* **`callLS_needRead`**: `callLS` at a bell with no key, where the drop test fails (`hd`).
* **`runLCS2_meanRead`**: `runLCS2` at `%mean` where `+mean-konst` gives no constant (`hk`); the two `match konst`
  inside the branch are at their `none` case (`%hme`, `%hmp`).
  (With a constant no need is read: `runLCS2_meanKonst` of `lemmas/RunS/RunMeanKonst.lean` is that equation.)

Third piece: **`envOf_need_G`**, the bridge from the model of the link scripts' entry of `+callee-need`
(`calleeNeedG`, table `Cnd`, on the typed tables of the door) to the field `need` of the driver's environment
(`Drv.envOf` / `Drv.senvOf`): with no hot jet, a set noun with the members of the class, and `map-local`, `top`
that read as the model's tables, `(Drv.envOf T scc ml top C).need b = calleeNeedG sccF mlF topF (needN C) b`.
`needN C` is the need of the straight in `nary` (`Class.lean`), which is what `+callee-compiled` returns.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total Formalization.SkaModel.Ana
open Lazy

section Read

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- A read that fails binds to a failure. -/
theorem read_none_bind {σ α β : Type} (f : α → StateT σ Option β) :
    ((fun s => (Option.none : Option α).map fun v => (v, s) : StateT σ Option α) >>= f) = fun _ => Option.none :=
  rfl

/-- A read that returns binds to the rest at the value. -/
theorem read_some_bind {σ α β : Type} (a : α) (f : α → StateT σ Option β) :
    ((fun s => (some a).map fun v => (v, s) : StateT σ Option α) >>= f) = f a :=
  rfl

/-- **The direct call with no key, behind the drop test, as a read of the callee's need bound to the rest.** -/
theorem callLS_needRead (env : CallEnv) (rp rq : CGoalL S → List Nat → CMS Map (NextL S)) (p q : Nomm) (b : Bell)
    (sup : Option Nomm) (goal : CGoalL S) (region : List Nat)
    (hd : ∀ laz th, goal = CGoalL.next laz th → (env.pure b && noneEquivalentL laz) = false) :
    callLS env rp rq p q (some (b, Option.none)) sup goal region =
      ((fun s => (env.need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed => do
        let sof := env.sof (made p sup) p q b bNed
        let subNed ← liftS (needOrdAllocRegs bNed)
        let subV := flattenNeed subNed
        let callBlock ← (match goal with
          | CGoalL.done => do
              let o ← liftS (emit ⟨[], [], jumpOpR b (env.ring b) Option.none subV⟩)
              if sof then softNew o 1 b (env.ring b) subNed (env.sure b) 0 0
              pure o
          | g => do
              let nex ← liftS (simpleNextL g)
              let (out, pro) ← kerfS nex
              let o ← liftS (emit ⟨[], [callOpR b (env.ring b) Option.none Option.none subV pro],
                Termin.hop (jmp0 out)⟩)
              if sof then softNew o 0 b (env.ring b) subNed (env.sure b) pro out
              pure o : CMS Map Nat)
        let nexArg0 : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩
        let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
        let nexFol ← (if safeFolFol q then pure ⟨ofSure Sure.bunt, nexArg.th⟩
          else rq (CGoalL.next (ofSure Sure.bunt) nexArg.th) region : CMS Map (NextL S))
        let nexFol ← liftS (pastL env.cod nexFol p region)
        let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
        copyLS nexSub nexFol.laz) := by
  unfold callLS
  cases goal with
  | next laz th =>
    simp only [hd laz th rfl, Bool.false_eq_true, if_false]
    cases hn : env.need b with
    | none => rw [read_none_bind]
    | some v => rw [read_some_bind]
  | done =>
    dsimp only
    cases hn : env.need b with
    | none => rw [read_none_bind]
    | some v => rw [read_some_bind]
  | pick z o =>
    dsimp only
    cases hn : env.need b with
    | none => rw [read_none_bind]
    | some v => rw [read_some_bind]

variable [HoonMapKeys Map]

/-- **The case `%mean` with no constant, as a read of the need of the trap's arm bound to the rest.** -/
theorem runLCS2_meanRead (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p : Nomm) (b : Bell)
    (q : Nomm) (body : Noun) (k : Option Noun) (goal : CGoalL S) (region : List Nat)
    (hk : meanKonst env b = Option.none) :
    runLCS2 (Map := Map) env snd sup (Nomm.mean p b q body k) goal region =
      ((fun s => (env.need b).map fun v => (v, s) : CMS Map NeedOrd) >>= fun bNed => do
        let subNed ← liftS (needOrdAllocRegs bNed)
        let subV := flattenNeed subNed
        let nex ← liftS (simpleNextL goal)
        let nex ← liftS (pastIfL snd nex q region)
        let epil ← liftS (emit ⟨[], [Pole.hme b subV body], Termin.hop nex.th⟩)
        let nexFol1 ← runLCS2 env snd sup q (CGoalL.next nex.laz (jmp0 epil)) region
        let nexFol2 ← liftS (lazyBound nexFol1 region)
        let prol ← liftS (emit ⟨[], [Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
        let nexArg0 : NextL S := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
        let nexArg ← (if snd p bNed then pure nexArg0 else do
          softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
          softBond nexArg0 region : CMS Map (NextL S))
        let nexTrap ← runLCS2 env snd sup p (CGoalL.next nexArg.laz nexArg.th) region
        copyLS nexTrap nexFol2.laz) := by
  rw [runLCS2]
  simp only [hk]
  cases hn : env.need b with
  | none => rw [read_none_bind]
  | some v => rw [read_some_bind]

end Read

/-! ## The bridge from the scripts' model of `+callee-need` to the driver's environment -/

/-- **`+callee-need` on the typed tables of the door is the field `need` of the driver's environment.**  `sccF`
is the set of the class, `mlF` the Nock's `map-local` (straights; the model keeps their needs in `ml`), `topF` the
Nock's `top`; no hot jet. -/
theorem needOf_G {T : Drv.Tab} (hhot : ∀ b, T.hot b = Option.none) {scc : List Bell} {sccF : FinMap Bell Unit}
    (hscc : ∀ b, Treap.has sccF b = true ↔ b ∈ scc) {ml top : Drv.Tbl NeedOrd}
    {mlF : FinMap Bell (Straight TM)} {topF : FinMap Bell NeedOrd}
    (hml : ∀ b ∈ scc, (Treap.get mlF b).map (·.need) = Drv.get ml b)
    (htop : ∀ b ∈ scc, Treap.get topF b = Drv.get top b) (C : Drv.Cache) (b : Bell) :
    Drv.needOf T scc ml top C b = calleeNeedG sccF mlF topF (needN C) b := by
  unfold Drv.needOf calleeNeedG
  rw [hhot b]
  by_cases hb : b ∈ scc
  · rw [if_pos hb, if_pos ((hscc b).mpr hb), hml b hb, htop b hb]
  · rw [if_neg hb, if_neg (fun h => hb ((hscc b).mp h))]
    rfl

/-- The same at the environment of `+run`. -/
theorem envOf_need_G {T : Drv.Tab} (hhot : ∀ b, T.hot b = Option.none) {scc : List Bell} {sccF : FinMap Bell Unit}
    (hscc : ∀ b, Treap.has sccF b = true ↔ b ∈ scc) {ml top : Drv.Tbl NeedOrd}
    {mlF : FinMap Bell (Straight TM)} {topF : FinMap Bell NeedOrd}
    (hml : ∀ b ∈ scc, (Treap.get mlF b).map (·.need) = Drv.get ml b)
    (htop : ∀ b ∈ scc, Treap.get topF b = Drv.get top b) (C : Drv.Cache) (b : Bell) :
    (Drv.envOf T scc ml top C).need b = calleeNeedG sccF mlF topF (needN C) b :=
  needOf_G hhot hscc hml htop C b

/-- The same at the environment of `+run-shape`. -/
theorem senvOf_need_G {T : Drv.Tab} (hhot : ∀ b, T.hot b = Option.none) {scc : List Bell} {sccF : FinMap Bell Unit}
    (hscc : ∀ b, Treap.has sccF b = true ↔ b ∈ scc) {ml top : Drv.Tbl NeedOrd}
    {mlF : FinMap Bell (Straight TM)} {topF : FinMap Bell NeedOrd}
    (hml : ∀ b ∈ scc, (Treap.get mlF b).map (·.need) = Drv.get ml b)
    (htop : ∀ b ∈ scc, Treap.get topF b = Drv.get top b) (C : Drv.Cache) (b : Bell) :
    (Drv.senvOf T scc ml top C).need b = calleeNeedG sccF mlF topF (needN C) b :=
  needOf_G hhot hscc hml htop C b

/-! ## `+sound` returns on the nomm of a member (owed to track PIL: the hypothesis `hsnd` of the trap of `+run`)

The model reads a crash of `+sound-far` as `|` (`sndOf`, `lemmas/Run/Model/Ska/SoundFar.lean`); the Hoon crashes
at a `%2` whose bell has no code (`got:by`, Hoon 8019) and at a `%10` at the axis 0 (`+cap`, 8038).  TOT's
`SndD cod 3 nm` (`lemmas/Total/ShapeRun.lean`) excludes both and gives `soundFar_some`; `SndD.sub` hands it to
every sub-nomm.  Here it is paid at the driver's table for the two nomms that the driver hands to `+run`. -/

/-- **(SOUND-COD) at depth 3 of the nomm that `member` compiles** (`(inlined b ..)`, Hoon 3506): the last clause
of TOT's `sweepStatics`, by itself. -/
theorem sndD_member {T : Drv.Tab} {order : List Bell} (ht : TabOK T) (hm : Members T order) {b : Bell}
    (hb : b ∈ order) {nm : Nomm} (hinl : T.inl b = some nm) : SndD T.code 3 nm := by
  obtain ⟨-, nm', hinl', h10, hcall⟩ := hm b hb
  rw [hinl] at hinl'
  cases hinl'
  exact ⟨h10, fun k hk => by
    obtain ⟨m', hm'⟩ := hcall k (infoB_sub_callB nm k hk)
    exact ⟨m', hm', sndD_code ht 2 k m' hm'⟩⟩

/-- The same of the nomm of the unary compile (`+compile-unary`, Hoon 3439: the code of the bell, not inlined). -/
theorem sndD_unary {T : Drv.Tab} (ht : TabOK T) {b : Bell} {m : Nomm} (hc : T.code b = some m) :
    SndD T.code 3 m :=
  sndD_code ht 3 b m hc

end Formalization.Link

#print axioms Formalization.Link.sndD_member
#print axioms Formalization.Link.sndD_unary
#print axioms Formalization.Link.callLS_needRead
#print axioms Formalization.Link.runLCS2_meanRead
#print axioms Formalization.Link.envOf_need_G
#print axioms Formalization.Link.senvOf_need_G
