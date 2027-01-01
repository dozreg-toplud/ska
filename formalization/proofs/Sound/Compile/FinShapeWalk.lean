import proofs.Sound.Compile.FinShapeSoM
import proofs.Sound.Compile.FinShapeBake
import proofs.Total.ShapeRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The walk: `+run-shape` against `+run`, the invariant and the law by cases

The step laws of the arms (`into_rel`, `split_rel`, `from_rel`, `copy_rel`, `past_rel`, `pastIf_rel`, `bound_rel`,
`sect_core`, `fork_rel`, `lerf_rel_blocks`) relate one step of `+run-shape` to one step of `+run`.  This file states
what the two walks keep between the steps, and the law of the walk AT ONE NOMM in the form that composes:

* `Own` (`FinShapeOwn.lean`): a soft label is the label of at most one entry among the needs alive at once;
* `GoalR`: the goals are related (`%pick` against `%pick`, `%done` against `%done`, a `laze` against a lazy need
  related by blocks);
* `StI`: the invariant of the two states under the renaming of the compile: every soft label is below `bo-gen`
  (`LabOK`), no identifier from `id-gen` up is in `sofs.gen`, the renamings of the blocks and of the forks are one
  to one and below `id-gen` / `bo-gen`;
* **`WalkAt senv env snd nm`**: where `+run` returns on `nm` from related goals and states, `+run-shape` returns, the
  renaming GROWS (`Rens.Le`), the results are related by blocks, the invariant holds behind, and THE FRAME: the
  entries `K` of the other needs alive (any list of entries with labels below `bo-gen` that share no soft label with
  the goal) keep their soft labels as they were and share none with the result.  The shape side's own invariant is
  `LazeOK` (`proofs/Total/ShapeRun.lean`), under its (S-STATIC) `ShOK`.

* The jump of the goal: the blocks of the jumps of the goal of `+run` (`gTh`) are below `bo-gen` and no soft
  labels (`ThOK`), and so is the block of the jump handed back.  (The walk of `+collapse-lazy-atom` runs its gate
  at the block of the goal's jump too: were it a soft label, the gate would retire it.)

PROVED here: `simAt_of_walk`: (SHAPE-SIM) at one compile from `WalkAt` at its nomm (and (S-STATIC) for the sweep's
return), so the statement of the walk is enough at the top; the cases `walk_cons`, `walk_n0`, `walk_n1`,
`walk_n3`, `walk_n4`, `walk_n5`, `walk_n7`, `walk_n10`, `walk_n11s`, `walk_n11d`, `walk_n12`, each from the law at
the sub-nomms.  The case `%6`, the indirect call and the induction over the nomm are in `FinShapeSix.lean`.

`WalkAt` at the direct call (`Nomm.n2 p q (some (b, k))`) and at `%mean`, where the entry of a soft
call is born, is in `FinShapeSix.lean`, with the theorem `walkAt_all` for every nomm.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-- The goals of the two walks, related. -/
inductive GoalR (sofs : LS) (sofp : TM SoftPart) (ρ : Rens) : GoalS LS → CGoalL LS → Prop
  | pick (z o : Jmp) : GoalR sofs sofp ρ GoalS.pick (CGoalL.pick z o)
  | done : GoalR sofs sofp ρ GoalS.done CGoalL.done
  | next {l : Laze LS} {z : Lazy LS} (th : Jmp) : RelB sofs sofp ρ l z →
      GoalR sofs sofp ρ (GoalS.next l) (CGoalL.next z th)

/-- The entries of the goal of `+run`. -/
def gEnts : CGoalL LS → List (LazyEnt LS)
  | CGoalL.next z _ => z.ents
  | _ => []

/-- The blocks of the jumps of a goal: the walk of `+collapse-lazy-atom` stands on the jump of a goal `%next`, and
a constant under `%pick` hands back one of its two jumps. -/
def gTh : CGoalL LS → List Nat
  | CGoalL.next _ th => [th.there]
  | CGoalL.pick z o => [z.there, o.there]
  | CGoalL.done => []

/-- A block below the counter that is no soft label. -/
abbrev ThOK (st : GenSf TM) (lb : Nat) : Prop := lb < st.g.bo ∧ HoonMap.get st.sofp lb = Option.none

/-- **The invariant of the two states** under the renaming of the compile. -/
structure StI (ρ : Rens) (rs : Comp.RSt LS) (st : GenSf TM) : Prop where
  lab : LabOK st
  fresh : ∀ i, rs.idg ≤ i → sofsHas rs.sofs i = false
  mo1 : Ren1 ρ.mo
  mf1 : Ren1 ρ.mf
  mob : ∀ a b, ρ.mo a b → a < rs.idg ∧ b < st.g.bo
  mfb : ∀ a b, ρ.mf a b → a < rs.idg ∧ b < st.g.bo
  msb : ∀ a b, ρ.ms a b → a < rs.idg
  top : SoftTop st

/-- **The law of the walk for a pair of runs**, in the form that composes. -/
def WalkF (mine : Rets) (rS : GoalS LS → SM LS (Laze LS)) (rL : CGoalL LS → List Nat → CMS TM (NextL LS)) : Prop :=
  ∀ (gS : GoalS LS) (gL : CGoalL LS) (region : List Nat) (rs : Comp.RSt LS) (st st' : GenSf TM) (ρ : Rens)
    (nex : NextL LS) (K : List (LazyEnt LS)),
    GoalR rs.sofs st.sofp ρ gS gL → LazeOK rs.idg (simpleSM mine gS) → StI ρ rs st →
    (∀ x ∈ gEnts gL, x.o < st.g.bo ∧ sureEmpty x.sure = false) →
    Own st.sofp (gEnts gL ++ K) → (∀ k ∈ K, k.o < st.g.bo) → (∀ lb ∈ gTh gL, ThOK st lb) →
    rL gL region st = some (nex, st') →
    ∃ l rs' ρ', rS gS rs = some (l, rs') ∧ ρ.Le ρ' ∧ RelB rs'.sofs st'.sofp ρ' l nex.laz ∧
      StI ρ' rs' st' ∧ LazeOK rs'.idg l ∧
      (∀ x ∈ nex.laz.ents, x.o < st'.g.bo ∧ sureEmpty x.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ st.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there

/-- **The law of the walk at one nomm**: under (S-STATIC) of the nomm. -/
def WalkAt (senv : ShapeEnv) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  Total.ShOK senv nm →
    WalkF senv.mine (runShape senv nm) (runLCS2 env snd nm)

variable {mine : Rets}

/-! ## Small steps -/

/-- What a step of `SR` says of the value the step returns. -/
theorem SR.got {α : Type} {m : SM LS α} {st st' : Comp.RSt LS} {Q : α → Comp.RSt LS → Prop} {a : α}
    (h : SR m st Q) (e : m st = some (a, st')) : Q a st' := by
  obtain ⟨a', st'', e', q⟩ := h
  rw [e] at e'
  cases e'
  exact q

theorem sm_bind {α β : Type} {m : SM LS α} {f : α → SM LS β} {st st1 : Comp.RSt LS} {a : α}
    {r : β × Comp.RSt LS} (e : m st = some (a, st1)) (h : f a st1 = some r) : (m >>= f) st = some r := by
  have h' : (m >>= f) st = (m st).bind (fun p => f p.1 p.2) := rfl
  rw [h', e]
  exact h

theorem thOK_fresh {st : GenSf TM} (h : LabOK st) {g' : Comp.Gen TM} (hb : st.g.bo < g'.bo) :
    ThOK ({ st with g := g' } : GenSf TM) st.g.bo := ⟨hb, labOK_none h _ (Nat.le_refl _)⟩

/-- Entries at blocks that are no soft labels do not count at a soft label. -/
theorem pre_count0 {sofp : TM SoftPart} {pre : List (LazyEnt LS)}
    (hp : ∀ y ∈ pre, HoonMap.get sofp y.o = Option.none) {lb : Nat} {p : SoftPart}
    (hs : HoonMap.get sofp lb = some p) : (pre.map (·.o)).count lb = 0 :=
  List.count_eq_zero_of_not_mem (fun hm => by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
    have e' : y.o = lb := e
    have := hp y hy
    rw [e', hs] at this
    cases this)

/-- The renaming with one more pair of blocks. -/
def Rens.addMo (ρ : Rens) (i o : Nat) : Rens := ⟨ρ.mf, fun a b => ρ.mo a b ∨ (a = i ∧ b = o), ρ.ms⟩

theorem Rens.le_addMo (ρ : Rens) (i o : Nat) : ρ.Le (ρ.addMo i o) :=
  ⟨fun _ _ h => h, fun _ _ h => Or.inl h, fun _ _ h => h⟩

/-- The invariant behind a step that moves the counters only. -/
theorem StI.step {ρ : Rens} {rs rs' : Comp.RSt LS} {st st' : GenSf TM} (h : StI ρ rs st) (hlab : LabOK st')
    (hbo : st.g.bo ≤ st'.g.bo) (hid : rs.idg ≤ rs'.idg)
    (hfresh : ∀ i, rs'.idg ≤ i → sofsHas rs'.sofs i = false) (hks : KsS st st') : StI ρ rs' st' :=
  ⟨hlab, hfresh, h.mo1, h.mf1, fun a b hab => by have := h.mob a b hab; omega,
    fun a b hab => by have := h.mfb a b hab; omega, fun a b hab => by have := h.msb a b hab; omega,
    h.top.step hks hbo⟩

theorem StI.gen {ρ : Rens} {rs : Comp.RSt LS} {st : GenSf TM} (h : StI ρ rs st) {g' : Comp.Gen TM}
    (hbo : st.g.bo ≤ g'.bo) : StI ρ rs { st with g := g' } :=
  h.step (fun l q hq => by
    have := h.lab l q hq
    show l < g'.bo
    omega) hbo (Nat.le_refl _) h.fresh (KsS.refl _)

/-- The invariant with the fresh pair of an identifier and a block. -/
theorem StI.addMo {ρ : Rens} {rs rs' : Comp.RSt LS} {st st' : GenSf TM} (h : StI ρ rs st)
    (hid : rs'.idg = rs.idg + 1) (hsofs : rs'.sofs = rs.sofs) (hbo : st'.g.bo = st.g.bo + 1)
    (hsofp : st'.sofp = st.sofp) (hsoft : st'.soft = st.soft) : StI (ρ.addMo rs.idg st.g.bo) rs' st' := by
  refine ⟨fun l q hq => ?_, fun i hi => ?_, ⟨@fun a b b' h1 h2 => ?_, @fun a a' b h1 h2 => ?_⟩, h.mf1,
    fun a b hab => ?_, fun a b hab => ?_, fun a b hab => ?_, h.top.step (KsS.of_eq hsoft) (by omega)⟩
  · rw [hsofp] at hq
    have := h.lab l q hq
    omega
  · rw [hsofs]
    exact h.fresh i (by omega)
  · have h1' : ρ.mo a b ∨ (a = rs.idg ∧ b = st.g.bo) := h1
    have h2' : ρ.mo a b' ∨ (a = rs.idg ∧ b' = st.g.bo) := h2
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
    · exact h.mo1.fn h1' h2'
    · have := (h.mob _ _ h1').1; omega
    · have := (h.mob _ _ h2').1; omega
    · omega
  · have h1' : ρ.mo a b ∨ (a = rs.idg ∧ b = st.g.bo) := h1
    have h2' : ρ.mo a' b ∨ (a' = rs.idg ∧ b = st.g.bo) := h2
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
    · exact h.mo1.inj h1' h2'
    · have := (h.mob _ _ h1').2; omega
    · have := (h.mob _ _ h2').2; omega
    · omega
  · have hab' : ρ.mo a b ∨ (a = rs.idg ∧ b = st.g.bo) := hab
    rcases hab' with hab' | hab'
    · have := h.mob _ _ hab'; omega
    · omega
  · have := h.mfb _ _ hab; omega
  · have := h.msb _ _ hab; omega

/-- **`+past` as a step of the walk**: the renaming grows by the fresh pair where the arm makes an entry. -/
theorem past_step {senv : ShapeEnv} {cod : Bell → Option Bool} {nom : Nomm} {region : List Nat} {ρ : Rens}
    {rs : Comp.RSt LS} {st : GenSf TM} {l : Laze LS} {nex nex' : NextL LS} {g' : Comp.Gen TM}
    (hI : StI ρ rs st) (hR : RelB rs.sofs st.sofp ρ l nex.laz) (hcod : hinted cod nom = hinted senv.pure nom)
    (hrun : pastL cod nex nom region st.g = some (nex', g')) :
    ∃ l' rs' ρ' pre, lazePast senv l nom rs = some (l', rs') ∧ ρ.Le ρ' ∧ RelB rs'.sofs st.sofp ρ' l' nex'.laz ∧
      StI ρ' rs' { st with g := g' } ∧ rs'.sofs = rs.sofs ∧ rs.idg ≤ rs'.idg ∧ st.g.bo ≤ g'.bo ∧
      nex'.laz.ents = pre ++ nex.laz.ents ∧
      (∀ y ∈ pre, y.o = st.g.bo ∧ st.g.bo < g'.bo ∧ sureEmpty y.sure = false) ∧
      (ThOK st nex.th.there → ThOK ({ st with g := g' } : GenSf TM) nex'.th.there) := by
  obtain ⟨l', rs', e, R, hsof, alt⟩ := past_rel (env := senv) (ρ := ρ.addMo rs.idg st.g.bo)
    (hR.move (ρ.le_addMo _ _) (fun _ _ => rfl) (fun _ _ => rfl)) hcod (hI.fresh _ (Nat.le_refl _))
    (labOK_none hI.lab _ (Nat.le_refl _)) (Or.inr ⟨rfl, rfl⟩) hrun
  rcases alt with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hid, hbo, eth, pre, epre, hpre⟩
  · exact ⟨_, _, ρ, [], e, Rens.Le.refl ρ, hR, hI, rfl, Nat.le_refl _, Nat.le_refl _, rfl,
      fun y hy => absurd hy List.not_mem_nil, fun h => h⟩
  · refine ⟨l', rs', _, pre, e, ρ.le_addMo _ _, ?_, hI.addMo hid hsof hbo rfl rfl, hsof, by omega, by omega, epre,
      fun y hy => ⟨(hpre y hy).1, by omega, (hpre y hy).2⟩, fun _ => ?_⟩
    · rw [hsof]
      exact R
    · rw [eth]
      exact thOK_fresh hI.lab (by omega)

/-! ## More steps: the final invariant of the shape side, simple goals, `+copy` -/

/-- The invariant of the laze that the shape walk returns: `runShape_ret`. -/
theorem lazeOK_final {senv : ShapeEnv} {nm : Nomm} (hs : Total.ShOK senv nm)
    {gS : GoalS LS} {rs rs' : Comp.RSt LS} {l : Laze LS}
    (hgo : LazeOK rs.idg (simpleSM senv.mine gS)) (e : runShape senv nm gS rs = some (l, rs')) : LazeOK rs'.idg l :=
  (SR.got (runShape_ret senv nm hs gS rs hgo) e).2.1

/-- Needs with no entry are related where their sure parts are. -/
theorem relB_sure {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {g : Laze LS} {z : Sure LS}
    (hn : g.sure.ned = needToOrd z.ned) (hl : SetEq g.sure.lok z.lok) (he : g.ents = []) :
    RelB sofs sofp ρ g (Lazy.ofSure z) :=
  ⟨hn, hl, by rw [he]; exact BlkE.nil⟩

/-- **`+copy` as a step of the walk.** -/
theorem copy_step {ρ : Rens} {rs : Comp.RSt LS} {s4 st' : GenSf TM} {nex1 nex : NextL LS} {z2 : Lazy LS}
    {l1 l2 : Laze LS} {K : List (LazyEnt LS)} (I4 : StI ρ rs s4)
    (R1 : RelB rs.sofs s4.sofp ρ l1 nex1.laz) (R2 : RelB rs.sofs s4.sofp ρ l2 z2)
    (ok1 : LazeOK rs.idg l1) (ok2 : LazeOK rs.idg l2)
    (fr1 : ∀ e ∈ nex1.laz.ents, e.o < s4.g.bo ∧ sureEmpty e.sure = false)
    (fr2 : ∀ e ∈ z2.ents, e.o < s4.g.bo ∧ sureEmpty e.sure = false)
    (O4 : Own s4.sofp (nex1.laz.ents ++ (z2.ents ++ K)))
    (hrun : copyLS nex1 z2 s4 = some (nex, st')) :
    ∃ l, lazeCopyM l1 l2 rs = some (l, rs) ∧ RelB rs.sofs st'.sofp ρ l nex.laz ∧ StI ρ rs st' ∧
      (∀ e ∈ nex.laz.ents, e.o < st'.g.bo ∧ sureEmpty e.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ s4.g.bo ≤ st'.g.bo ∧ st'.sofp = s4.sofp ∧ ThOK st' nex.th.there := by
  have hsoC := copyLS_so _ _ _ _ _ hrun
  unfold copyLS at hrun
  obtain ⟨o, s5, e5, hrun⟩ := bind_some hrun
  obtain ⟨g5, eE, rfl⟩ := liftS_inv e5
  obtain ⟨laz, s6, e6, hrun⟩ := bind_some hrun
  have hrun' : some ((⟨laz, jmp0 o⟩ : NextL LS), s6) = some (nex, st') := hrun
  cases hrun'
  obtain ⟨rfl, hb5⟩ := emit_inv eE
  obtain ⟨l, eC, RC, sofC, _, boC, entsC⟩ := copy_rel I4.mo1 I4.mf1 (sofs := rs.sofs)
    (st := { s4 with g := g5 }) R1 R2 ⟨ok1.sure.1, fun e he => (ok1.ent e he).1.1⟩
    ⟨ok2.sure.1, fun e he => (ok2.ent e he).1.1⟩ e6
  have boC' : st'.g.bo = g5.bo := boC
  have sofC' : st'.sofp = s4.sofp := sofC
  have O5 : Own st'.sofp (laz.ents ++ K) := copy_own (st := { s4 with g := g5 }) sofC (by
    intro lb p hs
    have := O4 lb p hs
    simp only [List.map_append, List.count_append] at this ⊢
    omega) e6
  refine ⟨l, ?_, RC, ?_, ?_, O5, by omega, sofC', by show s4.g.bo < st'.g.bo; omega,
    by rw [sofC']; exact labOK_none I4.lab _ (Nat.le_refl _)⟩
  · show (lazeCopy rs.sofs l1 l2).map (·, rs) = some (l, rs)
    rw [eC]; rfl
  · exact I4.step (fun lb q hq => by
      rw [sofC'] at hq
      have := I4.lab lb q hq
      omega) (by omega) (Nat.le_refl _) I4.fresh (KsS.of_eq hsoC)
  · intro e he
    obtain ⟨⟨b, hb, eo⟩, hne⟩ := entsC e he
    have hbb : b.o < s4.g.bo := by
      rcases List.mem_append.1 hb with hb | hb
      · exact (fr1 b hb).1
      · exact (fr2 b hb).1
    refine ⟨by rw [eo]; omega, ?_⟩
    rcases hne with h | h
    · exact h
    · rcases List.mem_append.1 h with h | h
      · exact (fr1 e h).2
      · exact (fr2 e h).2

/-! ## The node of two sub-runs: the halves of a goal -/

set_option maxHeartbeats 1600000 in
/-- **The two halves of a goal** (a cell under `%next`, the case `%10`): `+past` of the first half, the run of the
second, `+past`, the run of the first, `+copy`. -/
theorem walk_node {senv : ShapeEnv} {env : CallEnv} {x y : Nomm}
    {r1S r2S : GoalS LS → SM LS (Laze LS)} {r1 r2 : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (h1 : WalkF mine r1S r1) (h2 : WalkF mine r2S r2)
    (hcx : hinted env.cod x = hinted senv.pure x) (hcy : hinted env.cod y = hinted senv.pure y)
    (hx : ∃ b, hinted senv.pure x = some b) (hy : ∃ b, hinted senv.pure y = some b)
    {lh lt : Laze LS} {hed tel : Lazy LS} {th0 : Jmp} {region : List Nat} {rs : Comp.RSt LS}
    {sB st' : GenSf TM} {ρ : Rens} {nex : NextL LS} {K : List (LazyEnt LS)}
    (Rh : RelB rs.sofs sB.sofp ρ lh hed) (Rt : RelB rs.sofs sB.sofp ρ lt tel)
    (okh : LazeOK rs.idg lh) (okt : LazeOK rs.idg lt) (hI : StI ρ rs sB)
    (hfr : ∀ e ∈ hed.ents ++ tel.ents, e.o < sB.g.bo ∧ sureEmpty e.sure = false)
    (hO : Own sB.sofp ((hed.ents ++ tel.ents) ++ K)) (hK : ∀ k ∈ K, k.o < sB.g.bo)
    (hth0 : ThOK sB th0.there)
    (hrun : (do
      let nexh ← liftS (pastL env.cod ⟨hed, th0⟩ x region)
      let nex2 ← r2 (CGoalL.next tel nexh.th) region
      let nex2 ← liftS (pastL env.cod nex2 y region)
      let nex1 ← r1 (CGoalL.next nexh.laz nex2.th) region
      copyLS nex1 nex2.laz : CMS TM (NextL LS)) sB = some (nex, st')) :
    ∃ l rs' ρ', (do
        let hed ← lazePast senv lh x
        let l2 ← r2S (GoalS.next lt)
        let l2 ← lazePast senv l2 y
        let l1 ← r1S (GoalS.next hed)
        lazeCopyM l1 l2 : SM LS (Laze LS)) rs = some (l, rs') ∧
      ρ.Le ρ' ∧ RelB rs'.sofs st'.sofp ρ' l nex.laz ∧ StI ρ' rs' st' ∧
      (∀ e ∈ nex.laz.ents, e.o < st'.g.bo ∧ sureEmpty e.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ sB.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get sB.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there := by
  obtain ⟨nexh, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨gH, eP1, rfl⟩ := liftS_inv e1
  obtain ⟨nex2, s2, e2, hrun⟩ := bind_some hrun
  obtain ⟨nex2', s3, e3, hrun⟩ := bind_some hrun
  obtain ⟨g3, eP3, rfl⟩ := liftS_inv e3
  obtain ⟨nex1, s4, e4, hrun⟩ := bind_some hrun
  -- `+past` of the first half
  obtain ⟨lh', rs1, ρ1, pre1, eS1, le1, Rh1, I1, sof1, id1, bo1, ents1, hpre1, thP1⟩ :=
    past_step (senv := senv) hI Rh hcx eP1
  have thH : ThOK ({ sB with g := gH } : GenSf TM) nexh.th.there := thP1 hth0
  have okh1 : LazeOK rs1.idg lh' := (SR.got (lazePast_ret okh hx) eS1).2.1
  have Rt1 : RelB rs1.sofs sB.sofp ρ1 lt tel := Rt.move le1 (fun _ _ => by rw [sof1]) (fun _ _ => rfl)
  have new1 : ∀ e ∈ pre1, HoonMap.get sB.sofp e.o = Option.none := fun e he => by
    rw [(hpre1 e he).1]; exact labOK_none hI.lab _ (Nat.le_refl _)
  have frh : ∀ e ∈ nexh.laz.ents, e.o < gH.bo ∧ sureEmpty e.sure = false := fun e he => by
    rw [ents1] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨a, b, c⟩ := hpre1 e he
      exact ⟨by omega, c⟩
    · have := hfr e (List.mem_append_left _ he)
      exact ⟨by omega, this.2⟩
  have O1 : Own sB.sofp (tel.ents ++ (nexh.laz.ents ++ K)) := by
    intro lb p hs
    have c0 := pre_count0 new1 hs
    have := hO lb p hs
    rw [ents1]
    simp only [List.map_append, List.count_append] at this ⊢
    omega
  -- the run of the second half
  obtain ⟨l2, rs2, ρ2, eS2, le2, R2, I2, ok2, fr2, O2, bo2, id2, K2, sf2, th2⟩ :=
    h2 (GoalS.next lt) (CGoalL.next tel nexh.th) region rs1 ({ sB with g := gH } : GenSf TM) s2 ρ1 nex2 (nexh.laz.ents ++ K)
      (GoalR.next _ Rt1) (okt.mono id1) I1
      (fun e he => ⟨Nat.lt_of_lt_of_le (hfr e (List.mem_append_right _ he)).1 bo1,
        (hfr e (List.mem_append_right _ he)).2⟩)
      O1 (fun k hk => by
        rcases List.mem_append.1 hk with hk | hk
        · exact (frh k hk).1
        · exact Nat.lt_of_lt_of_le (hK k hk) bo1)
      (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact thH) e2
  have b2' : gH.bo ≤ s2.g.bo := bo2
  have Rh2 : RelB rs2.sofs s2.sofp ρ2 lh' nexh.laz := Rh1.move le2
    (fun e he => sf2 e.o (okh1.ent e he).2.2) (fun e he => K2 e (List.mem_append_left _ he))
  -- `+past` of what it handed back
  obtain ⟨l2', rs3, ρ3, pre3, eS3, le3, R3, I3, sof3, id3, bo3, ents3, hpre3, thP3⟩ :=
    past_step (senv := senv) I2 R2 hcy eP3
  have th3 : ThOK ({ s2 with g := g3 } : GenSf TM) nex2'.th.there := thP3 th2
  have ok3 : LazeOK rs3.idg l2' := (SR.got (lazePast_ret ok2 hy) eS3).2.1
  have Rh3 : RelB rs3.sofs s2.sofp ρ3 lh' nexh.laz := Rh2.move le3 (fun _ _ => by rw [sof3]) (fun _ _ => rfl)
  have new3 : ∀ e ∈ pre3, HoonMap.get s2.sofp e.o = Option.none := fun e he => by
    rw [(hpre3 e he).1]; exact labOK_none I2.lab _ (Nat.le_refl _)
  have fr3 : ∀ e ∈ nex2'.laz.ents, e.o < g3.bo ∧ sureEmpty e.sure = false := fun e he => by
    rw [ents3] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨a, b, c⟩ := hpre3 e he
      exact ⟨by omega, c⟩
    · have := fr2 e he
      exact ⟨by omega, this.2⟩
  have O3 : Own s2.sofp (nexh.laz.ents ++ (nex2'.laz.ents ++ K)) := by
    intro lb p hs
    have c0 := pre_count0 new3 hs
    have := O2 lb p hs
    rw [ents3]
    simp only [List.map_append, List.count_append] at this ⊢
    omega
  -- the run of the first half
  obtain ⟨l1, rs4, ρ4, eS4, le4, R1, I4, ok1, fr1, O4, bo4, id4, K4, sf4, th4⟩ :=
    h1 (GoalS.next lh') (CGoalL.next nexh.laz nex2'.th) region rs3 ({ s2 with g := g3 } : GenSf TM) s4 ρ3 nex1 (nex2'.laz.ents ++ K)
      (GoalR.next _ Rh3) (okh1.mono (Nat.le_trans id2 id3)) I3
      (fun e he => ⟨by
        have := (frh e he).1
        show e.o < g3.bo
        omega, (frh e he).2⟩)
      O3 (fun k hk => by
        show k.o < g3.bo
        rcases List.mem_append.1 hk with hk | hk
        · exact (fr3 k hk).1
        · have := hK k hk
          omega)
      (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact th3) e4
  have b4' : g3.bo ≤ s4.g.bo := bo4
  have R3' : RelB rs4.sofs s4.sofp ρ4 l2' nex2'.laz := R3.move le4
    (fun e he => sf4 e.o (ok3.ent e he).2.2) (fun e he => K4 e (List.mem_append_left _ he))
  -- `+copy`
  obtain ⟨l, eC, RC, IC, frC, OC, boC, sofC, thC⟩ := copy_step I4 R1 R3' ok1 (ok3.mono id4) fr1
    (fun e he => ⟨by have := (fr3 e he).1; omega, (fr3 e he).2⟩) O4 hrun
  refine ⟨l, rs4, ρ4, sm_bind eS1 (sm_bind eS2 (sm_bind eS3 (sm_bind eS4 eC))),
    (le1.trans le2).trans (le3.trans le4), RC, IC, frC, OC, by omega, by omega, ?_, ?_, thC⟩
  · intro k hk
    rw [sofC, K4 k (List.mem_append_right _ hk)]
    exact K2 k (List.mem_append_right _ hk)
  · intro i hi
    rw [sf4 i (by omega), sof3, sf2 i (by omega), sof1]

/-! ## Two sub-runs from goals with no entry -/

set_option maxHeartbeats 1600000 in
/-- **Two sub-runs from goals with no entry** (a cell under `%pick`, `%5`, `%12`, `%2` without a bell): the run
of the second, `+past`, the run of the first, `+copy`. -/
theorem walk_bin {senv : ShapeEnv} {env : CallEnv} {y : Nomm}
    {r1S r2S : GoalS LS → SM LS (Laze LS)} {r1 r2 : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (h1 : WalkF mine r1S r1) (h2 : WalkF mine r2S r2)
    (hcy : hinted env.cod y = hinted senv.pure y) (hy : ∃ b, hinted senv.pure y = some b)
    {g1 g2 : Laze LS} {z1 z2 : Sure LS} {th2 : Jmp} {region : List Nat} {rs : Comp.RSt LS}
    {sB st' : GenSf TM} {ρ : Rens} {nex : NextL LS} {K : List (LazyEnt LS)}
    (R1 : ∀ sofs sofp ρ, RelB sofs sofp ρ g1 (Lazy.ofSure z1))
    (R2 : ∀ sofs sofp ρ, RelB sofs sofp ρ g2 (Lazy.ofSure z2))
    (ok1 : ∀ n, LazeOK n g1) (ok2 : ∀ n, LazeOK n g2) (hI : StI ρ rs sB)
    (hO : Own sB.sofp K) (hK : ∀ k ∈ K, k.o < sB.g.bo) (hth2 : ThOK sB th2.there)
    (hrun : (do
      let nex2 ← r2 (CGoalL.next (Lazy.ofSure z2) th2) region
      let nex2 ← liftS (pastL env.cod nex2 y region)
      let nex1 ← r1 (CGoalL.next (Lazy.ofSure z1) nex2.th) region
      copyLS nex1 nex2.laz : CMS TM (NextL LS)) sB = some (nex, st')) :
    ∃ l rs' ρ', (do
        let l2 ← r2S (GoalS.next g2)
        let l2 ← lazePast senv l2 y
        let l1 ← r1S (GoalS.next g1)
        lazeCopyM l1 l2 : SM LS (Laze LS)) rs = some (l, rs') ∧
      ρ.Le ρ' ∧ RelB rs'.sofs st'.sofp ρ' l nex.laz ∧ StI ρ' rs' st' ∧
      (∀ e ∈ nex.laz.ents, e.o < st'.g.bo ∧ sureEmpty e.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ sB.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get sB.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there := by
  obtain ⟨nex2, s2, e2, hrun⟩ := bind_some hrun
  obtain ⟨nex2', s3, e3, hrun⟩ := bind_some hrun
  obtain ⟨g3, eP3, rfl⟩ := liftS_inv e3
  obtain ⟨nex1, s4, e4, hrun⟩ := bind_some hrun
  obtain ⟨l2, rs2, ρ2, eS2, le2, R2', I2, ok2', fr2, O2, bo2, id2, K2, sf2, th2'⟩ :=
    h2 (GoalS.next g2) (CGoalL.next (Lazy.ofSure z2) th2) region rs sB s2 ρ nex2 K
      (GoalR.next _ (R2 _ _ _)) (ok2 _) hI (fun e he => absurd he List.not_mem_nil) hO hK
      (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact hth2) e2
  obtain ⟨l2', rs3, ρ3, pre3, eS3, le3, R3, I3, sof3, id3, bo3, ents3, hpre3, thP3⟩ :=
    past_step (senv := senv) I2 R2' hcy eP3
  have th3 : ThOK ({ s2 with g := g3 } : GenSf TM) nex2'.th.there := thP3 th2'
  have ok3 : LazeOK rs3.idg l2' := (SR.got (lazePast_ret ok2' hy) eS3).2.1
  have new3 : ∀ e ∈ pre3, HoonMap.get s2.sofp e.o = Option.none := fun e he => by
    rw [(hpre3 e he).1]; exact labOK_none I2.lab _ (Nat.le_refl _)
  have fr3 : ∀ e ∈ nex2'.laz.ents, e.o < g3.bo ∧ sureEmpty e.sure = false := fun e he => by
    rw [ents3] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨a, b, c⟩ := hpre3 e he
      exact ⟨by omega, c⟩
    · have := fr2 e he
      exact ⟨by omega, this.2⟩
  have O3 : Own s2.sofp (nex2'.laz.ents ++ K) := by
    intro lb p hs
    have c0 := pre_count0 new3 hs
    have := O2 lb p hs
    rw [ents3]
    simp only [List.map_append, List.count_append] at this ⊢
    omega
  obtain ⟨l1, rs4, ρ4, eS4, le4, R1', I4, ok1', fr1, O4, bo4, id4, K4, sf4, th4⟩ :=
    h1 (GoalS.next g1) (CGoalL.next (Lazy.ofSure z1) nex2'.th) region rs3 ({ s2 with g := g3 } : GenSf TM) s4 ρ3
      nex1 (nex2'.laz.ents ++ K) (GoalR.next _ (R1 _ _ _)) (ok1 _) I3
      (fun e he => absurd he List.not_mem_nil) O3 (fun k hk => by
        show k.o < g3.bo
        rcases List.mem_append.1 hk with hk | hk
        · exact (fr3 k hk).1
        · have := hK k hk
          omega)
      (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact th3) e4
  have b4' : g3.bo ≤ s4.g.bo := bo4
  have R3' : RelB rs4.sofs s4.sofp ρ4 l2' nex2'.laz := R3.move le4
    (fun e he => sf4 e.o (ok3.ent e he).2.2) (fun e he => K4 e (List.mem_append_left _ he))
  obtain ⟨l, eC, RC, IC, frC, OC, boC, sofC, thC⟩ := copy_step I4 R1' R3' ok1' (ok3.mono id4) fr1
    (fun e he => ⟨by have := (fr3 e he).1; omega, (fr3 e he).2⟩) O4 hrun
  refine ⟨l, rs4, ρ4, sm_bind eS2 (sm_bind eS3 (sm_bind eS4 eC)), le2.trans (le3.trans le4), RC, IC, frC, OC,
    by omega, by omega, ?_, ?_, thC⟩
  · intro k hk
    rw [sofC, K4 k (List.mem_append_right _ hk)]
    exact K2 k hk
  · intro i hi
    rw [sf4 i (by omega), sof3, sf2 i hi]

/-! ## The case of a cell -/

/-- **The goal made simple** (`+simple-next`): a goal that is no need becomes the need of one fresh register. -/
theorem simple_step {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {gS : GoalS LS} {gL : CGoalL LS} {g g1 : Comp.Gen TM}
    {next : NextL LS} (hG : GoalR sofs sofp ρ gS gL)
    (hlab : ∀ lb, g.bo ≤ lb → HoonMap.get sofp lb = Option.none)
    (hth : ∀ lb ∈ gTh gL, lb < g.bo ∧ HoonMap.get sofp lb = Option.none)
    (h : simpleNextL gL g = some (next, g1)) :
    RelB sofs sofp ρ (simpleS gS) next.laz ∧ g.bo ≤ g1.bo ∧ next.laz.ents = gEnts gL ∧
      next.th.there < g1.bo ∧ HoonMap.get sofp next.th.there = Option.none := by
  cases hG with
  | pick z o =>
    unfold simpleNextL at h
    obtain ⟨r, ga, er, h⟩ := bindC_some h
    obtain ⟨o', gb, ee, h⟩ := bindC_some h
    have h' : some ((⟨Lazy.ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o'⟩ : NextL LS), gb) = some (next, g1) := h
    cases h'
    have b1 := re_inv er
    obtain ⟨rfl, b2⟩ := emit_inv ee
    exact ⟨relB_sure rfl (fun _ => Iff.rfl) rfl, by omega, rfl, by show ga.bo < _; omega,
      hlab _ (by show g.bo ≤ ga.bo; omega)⟩
  | done =>
    unfold simpleNextL at h
    obtain ⟨r, ga, er, h⟩ := bindC_some h
    obtain ⟨o', gb, ee, h⟩ := bindC_some h
    have h' : some ((⟨Lazy.ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o'⟩ : NextL LS), gb) = some (next, g1) := h
    cases h'
    have b1 := re_inv er
    obtain ⟨rfl, b2⟩ := emit_inv ee
    exact ⟨relB_sure rfl (fun _ => Iff.rfl) rfl, by omega, rfl, by show ga.bo < _; omega,
      hlab _ (by show g.bo ≤ ga.bo; omega)⟩
  | @next l z th R =>
    have h' : some ((⟨z, th⟩ : NextL LS), g) = some (next, g1) := h
    cases h'
    exact ⟨R, Nat.le_refl _, rfl, (hth _ (List.mem_singleton.2 rfl)).1, (hth _ (List.mem_singleton.2 rfl)).2⟩

/-- The simple goal of a function that returns in one register is the simple goal. -/
theorem simpleSM_one (gS : GoalS LS) : simpleSM Rets.one gS = simpleS gS := by
  cases gS <;> rfl

/-- `+rets-need` makes a need of the shape `rets-ord` and no block. -/
theorem retsNeed_ord : ∀ (ret : Rets) (g g' : Comp.Gen TM) (ned : Need), retsNeed ret g = some (ned, g') →
    needToOrd ned = retsOrd ret ∧ g'.bo = g.bo
  | Rets.one, g, g', ned, h => by
    unfold retsNeed at h
    obtain ⟨r, ga, er, h⟩ := bindC_some h
    have h' : some (Need.this r, ga) = some (ned, g') := h
    cases h'
    exact ⟨rfl, re_inv er⟩
  | Rets.pair p q, g, g', ned, h => by
    unfold retsNeed at h
    obtain ⟨hd, ga, e1, h⟩ := bindC_some h
    obtain ⟨tl, gb, e2, h⟩ := bindC_some h
    have h' : some (Need.pair hd tl, gb) = some (ned, g') := h
    cases h'
    obtain ⟨o1, b1⟩ := retsNeed_ord p g ga hd e1
    obtain ⟨o2, b2⟩ := retsNeed_ord q ga g' tl e2
    refine ⟨?_, by omega⟩
    show NeedOrd.pair (needToOrd hd) (needToOrd tl) = NeedOrd.pair (retsOrd p) (retsOrd q)
    rw [o1, o2]

/-- **The goal made simple in a function that returns in the shape `mine`** (`+simple-next` with `+done-next` at
`%done`): at `%done` the goal becomes the need of the registers of the parts, which is the need `rets-ord mine`
of the goal `%done` of `+run-shape`. -/
theorem simple_stepM {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {gS : GoalS LS} {gL : CGoalL LS} {g g1 : Comp.Gen TM}
    {next : NextL LS} (hG : GoalR sofs sofp ρ gS gL)
    (hlab : ∀ lb, g.bo ≤ lb → HoonMap.get sofp lb = Option.none)
    (hth : ∀ lb ∈ gTh gL, lb < g.bo ∧ HoonMap.get sofp lb = Option.none)
    (h : simpleNextM mine gL g = some (next, g1)) :
    RelB sofs sofp ρ (simpleSM mine gS) next.laz ∧ g.bo ≤ g1.bo ∧ next.laz.ents = gEnts gL ∧
      next.th.there < g1.bo ∧ HoonMap.get sofp next.th.there = Option.none := by
  cases mine with
  | one =>
    rw [simpleSM_one]
    exact simple_step hG hlab hth h
  | pair p q =>
    have hG' := hG
    cases hG with
    | pick z o => exact simple_step hG' hlab hth h
    | next th R => exact simple_step hG' hlab hth h
    | done =>
      have h1 : doneNext (Rets.pair p q) g = some (next, g1) := h
      unfold doneNext at h1
      obtain ⟨ned, ga, en, h1⟩ := bindC_some h1
      dsimp only at h1
      by_cases hv : flattenNeed ned = []
      · simp only [hv, ↓reduceIte] at h1
        cases h1
      · simp only [hv, ↓reduceIte] at h1
        obtain ⟨o', gb, ee, h1⟩ := bindC_some h1
        have h' : some ((⟨Lazy.ofSure ⟨ned, HoonSet.empty⟩, jmp0 o'⟩ : NextL LS), gb) = some (next, g1) := h1
        cases h'
        obtain ⟨ho, b1⟩ := retsNeed_ord _ _ _ _ en
        obtain ⟨rfl, b2⟩ := emit_inv ee
        exact ⟨relB_sure ho.symm (fun _ => Iff.rfl) rfl, by omega, rfl, by show ga.bo < _; omega,
          hlab _ (by show g.bo ≤ ga.bo; omega)⟩

set_option maxHeartbeats 1600000 in
/-- **A cell under `%next`**: `+split`, then the two halves. -/
theorem walk_consNext {senv : ShapeEnv} {env : CallEnv} {p q : Nomm}
    {rpS rqS : GoalS LS → SM LS (Laze LS)} {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (hp : WalkF mine rpS rp) (hq : WalkF mine rqS rq)
    (hcp : hinted env.cod p = hinted senv.pure p) (hcq : hinted env.cod q = hinted senv.pure q)
    (hhp : ∃ b, hinted senv.pure p = some b) (hhq : ∃ b, hinted senv.pure q = some b)
    {l : Laze LS} {laz : Lazy LS} {th : Jmp} {region : List Nat} {rs : Comp.RSt LS}
    {st st' : GenSf TM} {ρ : Rens} {nex : NextL LS} {K : List (LazyEnt LS)}
    (R : RelB rs.sofs st.sofp ρ l laz) (ok : LazeOK rs.idg l) (hI : StI ρ rs st)
    (hfr : ∀ x ∈ laz.ents, x.o < st.g.bo ∧ sureEmpty x.sure = false)
    (hO : Own st.sofp (laz.ents ++ K)) (hK : ∀ k ∈ K, k.o < st.g.bo)
    (hrun : (do
      let (hed, tel, o) ← splitLS ⟨laz, th⟩
      let nexh ← liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region)
      let nex2 ← rq (CGoalL.next tel nexh.th) region
      let nex2 ← liftS (pastL env.cod nex2 p region)
      let nex1 ← rp (CGoalL.next nexh.laz nex2.th) region
      copyLS nex1 nex2.laz : CMS TM (NextL LS)) st = some (nex, st')) :
    ∃ l' rs' ρ', consNext senv rpS rqS p q l rs = some (l', rs') ∧
      ρ.Le ρ' ∧ RelB rs'.sofs st'.sofp ρ' l' nex.laz ∧ StI ρ' rs' st' ∧
      (∀ e ∈ nex.laz.ents, e.o < st'.g.bo ∧ sureEmpty e.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ st.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there := by
  obtain ⟨⟨hed, tel, o⟩, s1, e1, hrun⟩ := bind_some hrun
  have hso1 := splitLS_so _ _ _ _ e1
  unfold splitLS at e1
  obtain ⟨o', sA, eE, e1⟩ := bind_some e1
  obtain ⟨gA, eEm, rfl⟩ := liftS_inv eE
  obtain ⟨⟨h, t⟩, sB, eL, e1⟩ := bind_some e1
  have e1' : some ((h, t, o'), sB) = some ((hed, tel, o), s1) := e1
  cases e1'
  obtain ⟨rfl, hbA⟩ := emit_inv eEm
  have labA : LabOK ({ st with g := gA } : GenSf TM) := fun lb q hq => by
    have := hI.lab lb q hq
    show lb < gA.bo
    omega
  have frA : ∀ x ∈ laz.ents, x.o < ({ st with g := gA } : GenSf TM).g.bo := fun x hx => by
    have := (hfr x hx).1
    show x.o < gA.bo
    omega
  have hKA : ∀ k ∈ K, k.o < ({ st with g := gA } : GenSf TM).g.bo := fun k hk => by
    have := hK k hk
    show k.o < gA.bo
    omega
  obtain ⟨ld, lr, eSp, Rd, Rr, F, frS⟩ := split_rel (st := ({ st with g := gA } : GenSf TM)) R labA frA
    (own_pairwise _ hO.left) eL
  obtain ⟨OS, KS, neS⟩ := split_own (K := K) labA frA (blkE_pc R.ents) F hO hKA eL
  obtain ⟨a, b, es', oka, okb, -, -⟩ := lazeSplit_ret ok
  rw [eSp] at es'
  cases es'
  have fb : gA.bo ≤ s1.g.bo := F.bo
  have IB : StI ρ rs s1 := hI.step F.lab (by omega) (Nat.le_refl _) hI.fresh (KsS.of_eq hso1)
  have th0 : ThOK s1 st.g.bo := ⟨by omega, F.non _ (by show st.g.bo < gA.bo; omega)
    (labOK_none hI.lab _ (Nat.le_refl _))⟩
  obtain ⟨l', rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN, thN⟩ :=
    walk_node (x := q) (y := p) hp hq hcq hcp hhq hhp Rd Rr oka okb IB (fun e he => ⟨frS e he, neS e he⟩) OS
      (fun k hk => by have := hK k hk; omega) th0 hrun
  refine ⟨l', rs', ρ', ?_, le, RN, IN, frN, ON, by omega, idN, fun k hk => by rw [KN k hk]; exact KS k hk, sfN, thN⟩
  unfold consNext
  refine sm_bind (a := (ld, lr)) (st1 := rs) ?_ eN
  show (lazeSplit l).map (·, rs) = some ((ld, lr), rs)
  rw [eSp]; rfl

set_option maxHeartbeats 1600000 in
/-- **The case of a cell.** -/
theorem walk_cons {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm}
    (hc : env.cod = senv.pure) (hmi : env.mine = senv.mine) (hp : WalkAt senv env snd p) (hq : WalkAt senv env snd q) :
    WalkAt senv env snd (Nomm.cons p q) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hP := hp hs.1
  have hQ := hq hs.2
  have hcp : hinted env.cod p = hinted senv.pure p := by rw [hc]
  have hcq : hinted env.cod q = hinted senv.pure q := by rw [hc]
  have hhp := Total.ShOK.hinted hs.1
  have hhq := Total.ShOK.hinted hs.2
  have fin := fun {l : Laze LS} {rs' : Comp.RSt LS} (e : runShape senv (Nomm.cons p q) gS rs = some (l, rs')) =>
    lazeOK_final hs hgo e
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  obtain ⟨goal', s0, e0, hrun⟩ := bind_some hrun
  cases hG with
  | pick z o =>
    have e0' : some ((CGoalL.pick z o : CGoalL LS), st) = some (goal', s0) := e0
    cases e0'
    dsimp only at hrun
    obtain ⟨ob, sb, eb, hrun⟩ := bind_some hrun
    obtain ⟨gb, eeb, rfl⟩ := liftS_inv eb
    obtain ⟨rfl, hbb⟩ := emit_inv eeb
    obtain ⟨l, rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN, thN⟩ :=
      walk_bin (senv := senv) (y := p) (g1 := noneL) (g2 := noneL) (z1 := Sure.bunt) (z2 := Sure.bunt) hP hQ hcp hhp
        (fun _ _ _ => relB_bunt BlkE.nil) (fun _ _ _ => relB_bunt BlkE.nil) lazeOK_none lazeOK_none
        (hI.gen (g' := gb) (by omega)) hO (fun k hk => by
          have := hK k hk
          show k.o < gb.bo
          omega) (thOK_fresh hI.lab (by omega)) hrun
    have eS : runShape senv (Nomm.cons p q) GoalS.pick rs = some (l, rs') := by
      rw [runShape]
      exact eN
    have boN' : gb.bo ≤ st'.g.bo := boN
    exact ⟨l, rs', ρ', eS, le, RN, IN, fin eS, frN, ON, by omega, idN, KN, sfN, thN⟩
  | done =>
    obtain ⟨nx, sa, ea, e0⟩ := bind_some e0
    obtain ⟨ga, eda, rfl⟩ := liftS_inv ea
    have e0' : some ((CGoalL.next nx.laz nx.th : CGoalL LS), ({ st with g := ga } : GenSf TM)) = some (goal', s0) := e0
    cases e0'
    dsimp only at hrun
    have eda' : simpleNextM env.mine (CGoalL.done : CGoalL LS) st.g = some (nx, ga) := by
      rw [← eda]
      cases env.mine <;> rfl
    obtain ⟨R, b1, en, -, -⟩ := simple_stepM (sofs := rs.sofs) (ρ := ρ) GoalR.done (labOK_none hI.lab) hth eda'
    rw [hmi] at R
    obtain ⟨l, rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN, thN⟩ :=
      walk_consNext (senv := senv) (l := doneL senv.mine) (st := ({ st with g := ga } : GenSf TM)) hP hQ hcp hcq hhp hhq
        R hgo (hI.gen (g' := ga) b1)
        (fun e he => by rw [en] at he; exact absurd he List.not_mem_nil) (by rw [en]; exact hO) (fun k hk => by
          have := hK k hk
          show k.o < ga.bo
          omega) hrun
    have eS : runShape senv (Nomm.cons p q) GoalS.done rs = some (l, rs') := by
      rw [runShape]
      exact eN
    have boN' : ga.bo ≤ st'.g.bo := boN
    exact ⟨l, rs', ρ', eS, le, RN, IN, fin eS, frN, ON, by omega, idN, KN, sfN, thN⟩
  | @next l laz th R =>
    have e0' : some ((CGoalL.next laz th : CGoalL LS), st) = some (goal', s0) := e0
    cases e0'
    dsimp only at hrun
    obtain ⟨l', rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN, thN⟩ :=
      walk_consNext (senv := senv) hP hQ hcp hcq hhp hhq R hgo hI hfr hO hK hrun
    have eS : runShape senv (Nomm.cons p q) (GoalS.next l) rs = some (l', rs') := by
      rw [runShape]
      exact eN
    exact ⟨l', rs', ρ', eS, le, RN, IN, fin eS, frN, ON, boN, idN, KN, sfN, thN⟩

/-! ## The cases `%0` and `%10` -/

set_option maxHeartbeats 1600000 in
/-- **The case `%0`**: `+bomb` at axis 0, the goal made simple at axis 1, `+soft-from` and `+from` else. -/
theorem walk_n0 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool}
    (hmi : env.mine = senv.mine) (ax : Nat) :
    WalkAt senv env snd (Nomm.n0 ax) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  by_cases h0 : ax = 0
  · rw [ite_eq_left h0] at hrun
    obtain ⟨g1, eB, rfl⟩ := liftS_inv hrun
    unfold bombL at eB
    obtain ⟨o, gb, ee, eB⟩ := bindC_some eB
    have eB' : some ((⟨Lazy.ofSure Sure.bunt, jmp0 o⟩ : NextL LS), gb) = some (nex, g1) := eB
    cases eB'
    obtain ⟨rfl, hb⟩ := emit_inv ee
    refine ⟨noneL, rs, ρ, ?_, Rens.Le.refl ρ, relB_bunt BlkE.nil, hI.gen (by omega), lazeOK_none _,
      fun e he => absurd he List.not_mem_nil, hO.right, by show st.g.bo ≤ g1.bo; omega, Nat.le_refl _,
      fun _ _ => rfl, fun _ _ => rfl, thOK_fresh hI.lab (by omega)⟩
    rw [runShape, ite_eq_left h0]
    rfl
  · rw [ite_eq_right h0] at hrun
    obtain ⟨next, s1, e1, hrun⟩ := bind_some hrun
    obtain ⟨g1, eS, rfl⟩ := liftS_inv e1
    obtain ⟨R, b1, en, tb, tn⟩ := simple_stepM hG (labOK_none hI.lab) hth eS
    rw [hmi] at R
    by_cases h1 : ax = 1
    · rw [ite_eq_left h1] at hrun
      have hrun' : some (next, ({ st with g := g1 } : GenSf TM)) = some (nex, st') := hrun
      cases hrun'
      refine ⟨simpleSM senv.mine gS, rs, ρ, ?_, Rens.Le.refl ρ, R, hI.gen b1, hgo, fun x hx => ?_, by rw [en]; exact hO, b1,
        Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, ⟨tb, tn⟩⟩
      · rw [runShape, ite_eq_right h0, ite_eq_left h1]
        rfl
      · rw [en] at hx
        have := (hfr x hx).1
        exact ⟨by show x.o < g1.bo; omega, (hfr x hx).2⟩
    · rw [ite_eq_right h1] at hrun
      obtain ⟨z1, s2, eF, hrun⟩ := bind_some hrun
      cases eFr : fromL ax z1 with
      | none =>
        rw [eFr] at hrun
        have hrun' : (Option.none : Option (NextL LS × GenSf TM)) = some (nex, st') := hrun
        cases hrun'
      | some z2 =>
        rw [eFr] at hrun
        have hrun' : some ((⟨z2, next.th⟩ : NextL LS), s2) = some (nex, st') := hrun
        cases hrun'
        have lab1 : LabOK ({ st with g := g1 } : GenSf TM) := fun lb q hq => by
          have := hI.lab lb q hq
          show lb < g1.bo
          omega
        have fr1 : ∀ x ∈ next.laz.ents, x.o < ({ st with g := g1 } : GenSf TM).g.bo := fun x hx => by
          rw [en] at hx
          have := (hfr x hx).1
          show x.o < g1.bo
          omega
        have ne1 : ∀ x ∈ next.laz.ents, sureEmpty x.sure = false := fun x hx => by
          rw [en] at hx
          exact (hfr x hx).2
        have hO' : Own st.sofp (next.laz.ents ++ K) := by rw [en]; exact hO
        have hK1 : ∀ k ∈ K, k.o < ({ st with g := g1 } : GenSf TM).g.bo := fun k hk => by
          have := hK k hk
          show k.o < g1.bo
          omega
        obtain ⟨l', eL, RF, F, frF, neF⟩ := from_rel (st := ({ st with g := g1 } : GenSf TM)) R lab1 fr1 ne1
          (own_pairwise _ hO'.left) eF eFr
        obtain ⟨OF, KF⟩ := from_own (K := K) lab1 fr1 F hO' hK1 eF eFr
        have fb : g1.bo ≤ st'.g.bo := F.bo
        have eS : runShape senv (Nomm.n0 ax) gS rs = some (l', rs) := by
          rw [runShape, ite_eq_right h0, ite_eq_right h1]
          show (lazeFrom ax (simpleSM senv.mine gS)).map (·, rs) = _
          rw [eL]; rfl
        exact ⟨l', rs, ρ, eS, Rens.Le.refl ρ, RF,
          hI.step F.lab (by omega) (Nat.le_refl _) hI.fresh (KsS.of_eq (softFrom_so (s := ({ st with g := g1 } : GenSf TM)) eF)),
          lazeOK_final hs hgo eS, fun x hx => ⟨frF x hx, neF x hx⟩, OF, by omega, Nat.le_refl _, KF,
          fun _ _ => rfl, ⟨by show next.th.there < st'.g.bo; omega, F.non _ tb tn⟩⟩

set_option maxHeartbeats 1600000 in
/-- **The case `%10`**: the goal made simple, `+into`, then the two halves. -/
theorem walk_n10 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {a : Nat} {v q : Nomm}
    (hc : env.cod = senv.pure) (hmi : env.mine = senv.mine) (hv : WalkAt senv env snd v) (hq : WalkAt senv env snd q) :
    WalkAt senv env snd (Nomm.n10 a v q) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hax : a ≠ 0 := hs.1
  have hV := hv hs.2.1
  have hQ := hq hs.2.2
  have hcv : hinted env.cod v = hinted senv.pure v := by rw [hc]
  have hcq : hinted env.cod q = hinted senv.pure q := by rw [hc]
  have hhv := Total.ShOK.hinted hs.2.1
  have hhq := Total.ShOK.hinted hs.2.2
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  obtain ⟨next, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨g1, eS, rfl⟩ := liftS_inv e1
  obtain ⟨R, b1, en, tb, tn⟩ := simple_stepM hG (labOK_none hI.lab) hth eS
  rw [hmi] at R
  obtain ⟨⟨don, rec, o⟩, s2, e2, hrun⟩ := bind_some hrun
  have hso2 := intoLS_so _ _ _ _ _ e2
  unfold intoLS at e2
  obtain ⟨o', sA, eE, e2⟩ := bind_some e2
  obtain ⟨gA, eEm, rfl⟩ := liftS_inv eE
  obtain ⟨⟨d, r⟩, sB, eL, e2⟩ := bind_some e2
  have e2' : some ((d, r, o'), sB) = some ((don, rec, o), s2) := e2
  cases e2'
  obtain ⟨rfl, hbA'⟩ := emit_inv eEm
  have hbA : gA.bo = g1.bo + 1 := hbA'
  clear hbA'
  have labA : LabOK ({ ({ st with g := g1 } : GenSf TM) with g := gA } : GenSf TM) := fun lb q hq => by
    have := hI.lab lb q hq
    show lb < gA.bo
    omega
  have frA : ∀ x ∈ next.laz.ents,
      x.o < ({ ({ st with g := g1 } : GenSf TM) with g := gA } : GenSf TM).g.bo := fun x hx => by
    rw [en] at hx
    have := (hfr x hx).1
    show x.o < gA.bo
    omega
  have hKA : ∀ k ∈ K, k.o < ({ ({ st with g := g1 } : GenSf TM) with g := gA } : GenSf TM).g.bo := fun k hk => by
    have := hK k hk
    show k.o < gA.bo
    omega
  have hO' : Own st.sofp (next.laz.ents ++ K) := by rw [en]; exact hO
  obtain ⟨ld, lr, eI, Rd, Rr, F, frS⟩ :=
    into_rel (st := ({ ({ st with g := g1 } : GenSf TM) with g := gA } : GenSf TM)) R labA frA
      (own_pairwise _ hO'.left) eL
  obtain ⟨OS, KS, neS⟩ := into_own (K := K) labA frA (blkE_pc R.ents) F hO' hKA eL
  obtain ⟨a', b', es', oka, okb, -, -⟩ := lazeInto_ret hax hgo
  rw [eI] at es'
  cases es'
  have fb : gA.bo ≤ s2.g.bo := F.bo
  have IB : StI ρ rs s2 := hI.step F.lab (by omega) (Nat.le_refl _) hI.fresh (KsS.of_eq hso2)
  have th0 : ThOK s2 g1.bo := ⟨by omega, F.non _ (by show g1.bo < gA.bo; omega) (labOK_none hI.lab _ b1)⟩
  obtain ⟨l', rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN, thN⟩ :=
    walk_node (x := v) (y := q) hQ hV hcv hcq hhv hhq Rr Rd okb oka IB
      (fun e he => by
        rcases List.mem_append.1 he with h | h
        · exact ⟨frS e (List.mem_append_right _ h), neS e (List.mem_append_right _ h)⟩
        · exact ⟨frS e (List.mem_append_left _ h), neS e (List.mem_append_left _ h)⟩)
      (OS.sub (L' := (rec.ents ++ don.ents) ++ K) fun lb => by
        simp only [List.map_append, List.count_append]
        omega)
      (fun k hk => by have := hK k hk; omega) th0 hrun
  have eSh : runShape senv (Nomm.n10 a v q) gS rs = some (l', rs') := by
    rw [runShape]
    refine sm_bind (a := (ld, lr)) (st1 := rs) ?_ eN
    show (lazeInto a (simpleSM senv.mine gS)).map (·, rs) = some ((ld, lr), rs)
    rw [eI]; rfl
  exact ⟨l', rs', ρ', eSh, le, RN, IN, lazeOK_final hs hgo eSh, frN, ON, by omega, idN,
    fun k hk => by rw [KN k hk]; exact KS k hk, sfN, thN⟩

/-! ## The last sub-run and `+copy`; `+past` in front of it -/

set_option maxHeartbeats 1600000 in
/-- **The last sub-run of a node and `+copy`** with a need held meanwhile. -/
theorem walk_last {r1S : GoalS LS → SM LS (Laze LS)} {r1 : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (h1 : WalkF mine r1S r1) {gS1 : GoalS LS} {gL1 : CGoalL LS} {l2 : Laze LS} {z2 : Lazy LS} {region : List Nat}
    {rs : Comp.RSt LS} {s st' : GenSf TM} {ρ : Rens} {nex : NextL LS} {K : List (LazyEnt LS)}
    (G1 : GoalR rs.sofs s.sofp ρ gS1 gL1) (ok1 : LazeOK rs.idg (simpleSM mine gS1))
    (fr1 : ∀ x ∈ gEnts gL1, x.o < s.g.bo ∧ sureEmpty x.sure = false)
    (R2 : RelB rs.sofs s.sofp ρ l2 z2) (ok2 : LazeOK rs.idg l2) (I : StI ρ rs s)
    (fr2 : ∀ e ∈ z2.ents, e.o < s.g.bo ∧ sureEmpty e.sure = false)
    (O : Own s.sofp (gEnts gL1 ++ (z2.ents ++ K))) (hK : ∀ k ∈ K, k.o < s.g.bo)
    (hth1 : ∀ lb ∈ gTh gL1, ThOK s lb)
    (hrun : (do
      let nex1 ← r1 gL1 region
      copyLS nex1 z2 : CMS TM (NextL LS)) s = some (nex, st')) :
    ∃ l rs' ρ', (do
        let l1 ← r1S gS1
        lazeCopyM l1 l2 : SM LS (Laze LS)) rs = some (l, rs') ∧
      ρ.Le ρ' ∧ RelB rs'.sofs st'.sofp ρ' l nex.laz ∧ StI ρ' rs' st' ∧
      (∀ e ∈ nex.laz.ents, e.o < st'.g.bo ∧ sureEmpty e.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ s.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get s.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there := by
  obtain ⟨nex1, s4, e4, hrun⟩ := bind_some hrun
  obtain ⟨l1, rs4, ρ4, eS4, le4, R1', I4, ok1', fr1', O4, bo4, id4, K4, sf4, th4⟩ :=
    h1 gS1 gL1 region rs s s4 ρ nex1 (z2.ents ++ K) G1 ok1 I fr1 O (fun k hk => by
      rcases List.mem_append.1 hk with hk | hk
      · exact (fr2 k hk).1
      · exact hK k hk) hth1 e4
  have R2' : RelB rs4.sofs s4.sofp ρ4 l2 z2 := R2.move le4
    (fun e he => sf4 e.o (ok2.ent e he).2.2) (fun e he => K4 e (List.mem_append_left _ he))
  obtain ⟨l, eC, RC, IC, frC, OC, boC, sofC, thC⟩ := copy_step I4 R1' R2' ok1' (ok2.mono id4) fr1'
    (fun e he => ⟨Nat.lt_of_lt_of_le (fr2 e he).1 bo4, (fr2 e he).2⟩) O4 hrun
  exact ⟨l, rs4, ρ4, sm_bind eS4 eC, le4, RC, IC, frC, OC, Nat.le_trans bo4 boC, id4,
    fun k hk => by rw [sofC]; exact K4 k (List.mem_append_right _ hk), sf4, thC⟩

set_option maxHeartbeats 1600000 in
/-- **`+past` of a need, the last sub-run from a goal with no entry, `+copy`.** -/
theorem walk_tail {senv : ShapeEnv} {env : CallEnv} {y : Nomm}
    {r1S : GoalS LS → SM LS (Laze LS)} {r1 : CGoalL LS → List Nat → CMS TM (NextL LS)} (h1 : WalkF mine r1S r1)
    (hcy : hinted env.cod y = hinted senv.pure y) (hy : ∃ b, hinted senv.pure y = some b)
    {g1 : Laze LS} {z1 : Sure LS} {l2 : Laze LS} {nex2 : NextL LS} {region : List Nat} {rs2 : Comp.RSt LS}
    {s2 st' : GenSf TM} {ρ2 : Rens} {nex : NextL LS} {K : List (LazyEnt LS)}
    (R1 : ∀ sofs sofp ρ, RelB sofs sofp ρ g1 (Lazy.ofSure z1)) (ok1 : ∀ n, LazeOK n g1)
    (R2 : RelB rs2.sofs s2.sofp ρ2 l2 nex2.laz) (ok2 : LazeOK rs2.idg l2) (I2 : StI ρ2 rs2 s2)
    (fr2 : ∀ e ∈ nex2.laz.ents, e.o < s2.g.bo ∧ sureEmpty e.sure = false)
    (O2 : Own s2.sofp (nex2.laz.ents ++ K)) (hK : ∀ k ∈ K, k.o < s2.g.bo)
    (hth2 : ThOK s2 nex2.th.there)
    (hrun : (do
      let nex2' ← liftS (pastL env.cod nex2 y region)
      let nex1 ← r1 (CGoalL.next (Lazy.ofSure z1) nex2'.th) region
      copyLS nex1 nex2'.laz : CMS TM (NextL LS)) s2 = some (nex, st')) :
    ∃ l rs' ρ', (do
        let l2' ← lazePast senv l2 y
        let l1 ← r1S (GoalS.next g1)
        lazeCopyM l1 l2' : SM LS (Laze LS)) rs2 = some (l, rs') ∧
      ρ2.Le ρ' ∧ RelB rs'.sofs st'.sofp ρ' l nex.laz ∧ StI ρ' rs' st' ∧
      (∀ e ∈ nex.laz.ents, e.o < st'.g.bo ∧ sureEmpty e.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ s2.g.bo ≤ st'.g.bo ∧ rs2.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get s2.sofp k.o) ∧
      (∀ i, i < rs2.idg → sofsHas rs'.sofs i = sofsHas rs2.sofs i) ∧ ThOK st' nex.th.there := by
  obtain ⟨nex2', s3, e3, hrun⟩ := bind_some hrun
  obtain ⟨g3, eP3, rfl⟩ := liftS_inv e3
  obtain ⟨l2', rs3, ρ3, pre3, eS3, le3, R3, I3, sof3, id3, bo3, ents3, hpre3, thP3⟩ :=
    past_step (senv := senv) I2 R2 hcy eP3
  have th3 : ThOK ({ s2 with g := g3 } : GenSf TM) nex2'.th.there := thP3 hth2
  have ok3 : LazeOK rs3.idg l2' := (SR.got (lazePast_ret ok2 hy) eS3).2.1
  have new3 : ∀ e ∈ pre3, HoonMap.get s2.sofp e.o = Option.none := fun e he => by
    rw [(hpre3 e he).1]; exact labOK_none I2.lab _ (Nat.le_refl _)
  have fr3 : ∀ e ∈ nex2'.laz.ents, e.o < g3.bo ∧ sureEmpty e.sure = false := fun e he => by
    rw [ents3] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨a, b, c⟩ := hpre3 e he
      exact ⟨by omega, c⟩
    · have := fr2 e he
      exact ⟨by omega, this.2⟩
  have O3 : Own s2.sofp (nex2'.laz.ents ++ K) := by
    intro lb p hs
    have c0 := pre_count0 new3 hs
    have := O2 lb p hs
    rw [ents3]
    simp only [List.map_append, List.count_append] at this ⊢
    omega
  obtain ⟨l, rs', ρ', eL, leL, RL, IL, frL, OL, boL, idL, KL, sfL, thL⟩ :=
    walk_last (rs := rs3) (s := ({ s2 with g := g3 } : GenSf TM)) (K := K) h1
      (gS1 := GoalS.next g1) (gL1 := CGoalL.next (Lazy.ofSure z1) nex2'.th)
      (GoalR.next _ (R1 _ _ _)) (ok1 _) (fun e he => absurd he List.not_mem_nil) R3 ok3 I3 fr3 O3
      (fun k hk => by have := hK k hk; show k.o < g3.bo; omega)
      (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact th3) hrun
  have boL' : g3.bo ≤ st'.g.bo := boL
  exact ⟨l, rs', ρ', sm_bind eS3 eL, le3.trans leL, RL, IL, frL, OL, by omega, by omega, KL,
    fun i hi => by rw [sfL i (by omega), sof3], thL⟩

/-! ## The hints -/

/-- **`+past-if` as a step of the walk.** -/
theorem pastIf_step {senv : ShapeEnv} {snd : Nomm → NeedOrd → Bool} {nom : Nomm} {region : List Nat} {ρ : Rens}
    {rs : Comp.RSt LS} {st : GenSf TM} {l : Laze LS} {nex nex' : NextL LS} {g' : Comp.Gen TM}
    (hI : StI ρ rs st) (hR : RelB rs.sofs st.sofp ρ l nex.laz)
    (hsnd : HoonSet.small l.sure.lok = true → soundS senv nom l.sure.ned = some (snd nom l.sure.ned))
    (hrun : pastIfL snd nex nom region st.g = some (nex', g')) :
    ∃ l' rs' ρ' pre, lazePastIf senv l nom rs = some (l', rs') ∧ ρ.Le ρ' ∧ RelB rs'.sofs st.sofp ρ' l' nex'.laz ∧
      StI ρ' rs' { st with g := g' } ∧ rs'.sofs = rs.sofs ∧ rs.idg ≤ rs'.idg ∧ st.g.bo ≤ g'.bo ∧
      nex'.laz.ents = pre ++ nex.laz.ents ∧
      (∀ y ∈ pre, y.o = st.g.bo ∧ st.g.bo < g'.bo ∧ sureEmpty y.sure = false) ∧
      (ThOK st nex.th.there → ThOK ({ st with g := g' } : GenSf TM) nex'.th.there) := by
  obtain ⟨l', rs', e, R, hsof, alt⟩ := pastIf_rel (env := senv) (ρ := ρ.addMo rs.idg st.g.bo) (rs := rs)
    (hR.move (ρ.le_addMo _ _) (fun _ _ => rfl) (fun _ _ => rfl)) hsnd (hI.fresh _ (Nat.le_refl _))
    (labOK_none hI.lab _ (Nat.le_refl _)) (Or.inr ⟨rfl, rfl⟩) hrun
  rcases alt with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hid, hbo, eth, pre, epre, hpre⟩
  · exact ⟨_, _, ρ, [], e, Rens.Le.refl ρ, hR, hI, rfl, Nat.le_refl _, Nat.le_refl _, rfl,
      fun y hy => absurd hy List.not_mem_nil, fun h => h⟩
  · refine ⟨l', rs', _, pre, e, ρ.le_addMo _ _, ?_, hI.addMo hid hsof hbo rfl rfl, hsof, by omega, by omega, epre,
      fun y hy => ⟨(hpre y hy).1, by omega, (hpre y hy).2⟩, fun _ => ?_⟩
    · rw [hsof]
      exact R
    · rw [eth]
      exact thOK_fresh hI.lab (by omega)

/-- **`+bound` as a step of the walk** (`+laze-bound` with the next identifier). -/
theorem bound_step {region : List Nat} {ρ : Rens} {rs : Comp.RSt LS} {st : GenSf TM} {l : Laze LS}
    {nex nex' : NextL LS} {g' : Comp.Gen TM} (hI : StI ρ rs st) (hR : RelB rs.sofs st.sofp ρ l nex.laz)
    (hrun : lazyBound nex region st.g = some (nex', g')) :
    ∃ ρ' pre, ρ.Le ρ' ∧ RelB rs.sofs st.sofp ρ' (lazeBound rs.idg l) nex'.laz ∧
      StI ρ' ({ rs with idg := rs.idg + 1 } : Comp.RSt LS) { st with g := g' } ∧ g'.bo = st.g.bo + 1 ∧
      nex'.laz.ents = pre ++ nex.laz.ents ∧ (∀ y ∈ pre, y.o = st.g.bo ∧ sureEmpty y.sure = false) ∧
      ThOK ({ st with g := g' } : GenSf TM) nex'.th.there := by
  obtain ⟨R, hbo, eth, pre, epre, hpre⟩ := bound_rel (ρ := ρ.addMo rs.idg st.g.bo) (i := rs.idg)
    (hR.move (ρ.le_addMo _ _) (fun _ _ => rfl) (fun _ _ => rfl)) (hI.fresh _ (Nat.le_refl _))
    (labOK_none hI.lab _ (Nat.le_refl _)) (Or.inr ⟨rfl, rfl⟩) hrun
  exact ⟨_, pre, ρ.le_addMo _ _, R, hI.addMo rfl rfl hbo rfl rfl, hbo, epre, hpre,
    by rw [eth]; exact thOK_fresh hI.lab (by omega)⟩

set_option maxHeartbeats 1600000 in
/-- **The front of a hint**: the goal made simple, `+past-if`. -/
theorem hint_pre {senv : ShapeEnv} {snd : Nomm → NeedOrd → Bool} {q : Nomm} {gS : GoalS LS} {gL : CGoalL LS}
    {region : List Nat} {rs : Comp.RSt LS} {st : GenSf TM} {ρ : Rens} {K : List (LazyEnt LS)}
    {next nex2 : NextL LS} {g1 g2 : Comp.Gen TM}
    (hG : GoalR rs.sofs st.sofp ρ gS gL) (hgo : LazeOK rs.idg (simpleSM mine gS)) (hI : StI ρ rs st)
    (hfr : ∀ x ∈ gEnts gL, x.o < st.g.bo ∧ sureEmpty x.sure = false)
    (hO : Own st.sofp (gEnts gL ++ K)) (hth : ∀ lb ∈ gTh gL, ThOK st lb) (hsq : Total.SndS senv q)
    (hsn : ∀ nom ned b, soundS senv nom ned = some b → snd nom ned = b)
    (eS : simpleNextM mine gL st.g = some (next, g1)) (eP : pastIfL snd next q region g1 = some (nex2, g2)) :
    ∃ gol rs1 ρ1, lazePastIf senv (simpleSM mine gS) q rs = some (gol, rs1) ∧ ρ.Le ρ1 ∧
      RelB rs1.sofs st.sofp ρ1 gol nex2.laz ∧ StI ρ1 rs1 { st with g := g2 } ∧ LazeOK rs1.idg gol ∧
      rs1.sofs = rs.sofs ∧ rs.idg ≤ rs1.idg ∧ st.g.bo ≤ g2.bo ∧
      (∀ x ∈ nex2.laz.ents, x.o < g2.bo ∧ sureEmpty x.sure = false) ∧ Own st.sofp (nex2.laz.ents ++ K) := by
  obtain ⟨R, b1, en, tb, tn⟩ := simple_stepM hG (labOK_none hI.lab) hth eS
  have I1 : StI ρ rs ({ st with g := g1 } : GenSf TM) := hI.gen b1
  obtain ⟨gol, rs1, ρ1, pre1, eS1, le1, R1, I1', sof1, id1, bo1, ents1, hpre1, thP⟩ :=
    pastIf_step (senv := senv) (snd := snd) (nom := q) I1 R (fun _ => by
      obtain ⟨b, eb⟩ := hsq (simpleSM mine gS).sure.ned
      rw [eb, hsn _ _ _ eb]) eP
  have okgol : LazeOK rs1.idg gol := (SR.got (lazePastIf_ret hgo hsq) eS1).2.1
  have bo1' : g1.bo ≤ g2.bo := bo1
  have new1 : ∀ e ∈ pre1, HoonMap.get st.sofp e.o = Option.none := fun e he => by
    rw [(hpre1 e he).1]; exact labOK_none I1.lab _ (Nat.le_refl _)
  refine ⟨gol, rs1, ρ1, eS1, le1, R1, I1', okgol, sof1, id1, by omega, fun x hx => ?_, ?_⟩
  · rw [ents1] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have a : x.o = g1.bo := (hpre1 x hx).1
      have b : g1.bo < g2.bo := (hpre1 x hx).2.1
      exact ⟨by omega, (hpre1 x hx).2.2⟩
    · rw [en] at hx
      have := (hfr x hx).1
      exact ⟨by omega, (hfr x hx).2⟩
  · intro lb p hs
    have c0 := pre_count0 new1 hs
    have := hO lb p hs
    rw [ents1, en]
    simp only [List.map_append, List.count_append] at this ⊢
    omega

set_option maxHeartbeats 1600000 in
/-- **The body of a hint and `+bound`.** -/
theorem hint_fol {rqS : GoalS LS → SM LS (Laze LS)} {rq : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (hQ : WalkF mine rqS rq) {gol : Laze LS} {z : Lazy LS} {th : Jmp} {region : List Nat} {rs1 : Comp.RSt LS}
    {sC s4 : GenSf TM} {ρ1 : Rens} {nexFol nexFol' : NextL LS} {g5 : Comp.Gen TM} {K : List (LazyEnt LS)}
    (R1 : RelB rs1.sofs sC.sofp ρ1 gol z) (ok : LazeOK rs1.idg gol) (I : StI ρ1 rs1 sC)
    (fr : ∀ x ∈ z.ents, x.o < sC.g.bo ∧ sureEmpty x.sure = false)
    (O : Own sC.sofp (z.ents ++ K)) (hK : ∀ k ∈ K, k.o < sC.g.bo) (hthC : ThOK sC th.there)
    (e4 : rq (CGoalL.next z th) region sC = some (nexFol, s4))
    (eB : lazyBound nexFol region s4.g = some (nexFol', g5)) :
    ∃ lf rsq ρ', rqS (GoalS.next gol) rs1 = some (lf, rsq) ∧ ρ1.Le ρ' ∧
      RelB rsq.sofs s4.sofp ρ' (lazeBound rsq.idg lf) nexFol'.laz ∧
      StI ρ' ({ rsq with idg := rsq.idg + 1 } : Comp.RSt LS) { s4 with g := g5 } ∧
      LazeOK (rsq.idg + 1) (lazeBound rsq.idg lf) ∧
      (∀ x ∈ nexFol'.laz.ents, x.o < g5.bo ∧ sureEmpty x.sure = false) ∧
      Own s4.sofp (nexFol'.laz.ents ++ K) ∧ sC.g.bo ≤ g5.bo ∧ rs1.idg ≤ rsq.idg ∧
      (∀ k ∈ K, HoonMap.get s4.sofp k.o = HoonMap.get sC.sofp k.o) ∧
      (∀ i, i < rs1.idg → sofsHas rsq.sofs i = sofsHas rs1.sofs i) ∧
      ThOK ({ s4 with g := g5 } : GenSf TM) nexFol'.th.there := by
  obtain ⟨lf, rs2, ρ2, eS2, le2, R2, I2, ok2, fr2, O2, bo2, id2, K2, sf2, th2⟩ :=
    hQ (GoalS.next gol) (CGoalL.next z th) region rs1 sC s4 ρ1 nexFol K (GoalR.next _ R1) ok I fr O hK
      (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact hthC) e4
  obtain ⟨ρ3, pre3, le3, R3, I3, hb5, ents5, hpre5, thB⟩ := bound_step I2 R2 eB
  have new3 : ∀ e ∈ pre3, HoonMap.get s4.sofp e.o = Option.none := fun e he => by
    rw [(hpre5 e he).1]; exact labOK_none I2.lab _ (Nat.le_refl _)
  refine ⟨lf, rs2, ρ3, eS2, le2.trans le3, R3, I3, (lazeBound_ok ok2).1, fun x hx => ?_, ?_, by omega, id2, K2, sf2, thB⟩
  · rw [ents5] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have a := (hpre5 x hx).1
      exact ⟨by omega, (hpre5 x hx).2⟩
    · have := (fr2 x hx).1
      exact ⟨by omega, (fr2 x hx).2⟩
  · intro lb p hs
    have c0 := pre_count0 new3 hs
    have := O2 lb p hs
    rw [ents5]
    simp only [List.map_append, List.count_append] at this ⊢
    omega

set_option maxHeartbeats 1600000 in
/-- **The case of a static hint.** -/
theorem walk_n11s {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {tag : Nat} {q : Nomm}
    {body : Noun} (hmi : env.mine = senv.mine) (hsn : ∀ nom ned b, soundS senv nom ned = some b → snd nom ned = b)
    (hq : WalkAt senv env snd q) : WalkAt senv env snd (Nomm.n11s tag q body) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hQ := hq hs.2
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  cases ht : hintStatic tag with
  | false =>
    simp only [ht, Bool.not_false, ↓reduceIte] at hrun
    have eSh : runShape senv (Nomm.n11s tag q body) gS = runShape senv q gS := by
      rw [runShape]
      simp only [ht, Bool.not_false, ↓reduceIte]
    rw [eSh]
    exact hQ gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  | true =>
    simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨next, s1, e1, hrun⟩ := bind_some hrun
    obtain ⟨g1, eS, rfl⟩ := liftS_inv e1
    rw [hmi] at eS
    obtain ⟨nex2, s2, e2, hrun⟩ := bind_some hrun
    obtain ⟨g2, eP, rfl⟩ := liftS_inv e2
    obtain ⟨gol, rs1, ρ1, eS1, le1, R1, I1, okg, sof1, id1, bo1, fr1, O1⟩ :=
      hint_pre (K := K) hG hgo hI hfr hO hth hs.1 hsn eS eP
    obtain ⟨epil, s3, e3, hrun⟩ := bind_some hrun
    obtain ⟨g3, eE, rfl⟩ := liftS_inv e3
    obtain ⟨rfl, hb3'⟩ := emit_inv eE
    have hb3 : g3.bo = g2.bo + 1 := hb3'
    clear hb3'
    obtain ⟨nexFol, s4, e4, hrun⟩ := bind_some hrun
    obtain ⟨nexFol', s5, e5, hrun⟩ := bind_some hrun
    obtain ⟨g5, eB, rfl⟩ := liftS_inv e5
    obtain ⟨lf, rsq, ρ', eS2, le2, R3, I3, ok3, fr3, O3, bo3, id3, K3, sf3, thF⟩ :=
      hint_fol (sC := ({ st with g := g3 } : GenSf TM)) (K := K) hQ R1 okg
        (I1.gen (g' := g3) (by show g2.bo ≤ g3.bo; omega))
        (fun x hx => ⟨by have := (fr1 x hx).1; show x.o < g3.bo; omega, (fr1 x hx).2⟩) O1
        (fun k hk => by have := hK k hk; show k.o < g3.bo; omega)
        (thOK_fresh (st := ({ st with g := g2 } : GenSf TM)) I1.lab (by show g2.bo < g3.bo; omega)) e4 eB
    have bo3' : g3.bo ≤ g5.bo := bo3
    obtain ⟨prol, s6, e6, hrun⟩ := bind_some hrun
    obtain ⟨g6, eE6, rfl⟩ := liftS_inv e6
    obtain ⟨rfl, hb6'⟩ := emit_inv eE6
    have hb6 : g6.bo = g5.bo + 1 := hb6'
    clear hb6'
    have hrun' : some ((⟨nexFol'.laz, jmp0 g5.bo⟩ : NextL LS),
        ({ ({ s4 with g := g5 } : GenSf TM) with g := g6 } : GenSf TM)) = some (nex, st') := hrun
    cases hrun'
    refine ⟨lazeBound rsq.idg lf, { rsq with idg := rsq.idg + 1 }, ρ', ?_, le1.trans le2, R3,
      I3.gen (g' := g6) (by show g5.bo ≤ g6.bo; omega), ok3,
      fun x hx => ⟨by have := (fr3 x hx).1; show x.o < g6.bo; omega, (fr3 x hx).2⟩, O3,
      by show st.g.bo ≤ g6.bo; omega, by show rs.idg ≤ rsq.idg + 1; omega, K3, fun i hi => ?_,
      thOK_fresh (st := ({ s4 with g := g5 } : GenSf TM)) I3.lab (by show g5.bo < g6.bo; omega)⟩
    · rw [runShape]
      simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact sm_bind eS1 (sm_bind eS2 rfl)
    · show sofsHas rsq.sofs i = _
      rw [sf3 i (by omega), sof1]

set_option maxHeartbeats 1600000 in
/-- **The case of a dynamic hint.** -/
theorem walk_n11d {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {tag : Nat} {h q : Nomm}
    {body : Noun} (hc : env.cod = senv.pure) (hmi : env.mine = senv.mine)
    (hsn : ∀ nom ned b, soundS senv nom ned = some b → snd nom ned = b)
    (hh : WalkAt senv env snd h) (hq : WalkAt senv env snd q) :
    WalkAt senv env snd (Nomm.n11d tag h q body) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hH := hh hs.2.1
  have hQ := hq hs.2.2
  have hch : hinted env.cod h = hinted senv.pure h := by rw [hc]
  have hhh := Total.ShOK.hinted hs.2.1
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  cases ht : hintDynamic tag with
  | false =>
    simp only [ht, Bool.not_false, ↓reduceIte] at hrun
    obtain ⟨nexFol, s1, e1, hrun⟩ := bind_some hrun
    obtain ⟨lf, rs1, ρ1, eS1, le1, R1, I1, ok1, fr1, O1, bo1, id1, K1, sf1, th1⟩ :=
      hQ gS gL region rs st s1 ρ nexFol K hG hgo hI hfr hO hK hth e1
    by_cases hsafe : safeNomm h = true
    · rw [ite_eq_left hsafe] at hrun
      have hrun' : some (nexFol, s1) = some (nex, st') := hrun
      cases hrun'
      refine ⟨lf, rs1, ρ1, ?_, le1, R1, I1, ok1, fr1, O1, bo1, id1, K1, sf1, th1⟩
      rw [runShape]
      simp only [ht, Bool.not_false, ↓reduceIte]
      exact sm_bind eS1 (by rw [ite_eq_left hsafe]; rfl)
    · rw [ite_eq_right hsafe] at hrun
      obtain ⟨l, rs', ρ', eT, leT, RT, IT, frT, OT, boT, idT, KT, sfT, thT⟩ :=
        walk_tail (senv := senv) (y := h) (g1 := noneL) (z1 := Sure.bunt) hH hch hhh
          (fun _ _ _ => relB_bunt BlkE.nil) lazeOK_none R1 ok1 I1 fr1 O1
          (fun k hk => Nat.lt_of_lt_of_le (hK k hk) bo1) th1 hrun
      have eSh : runShape senv (Nomm.n11d tag h q body) gS rs = some (l, rs') := by
        rw [runShape]
        simp only [ht, Bool.not_false, ↓reduceIte]
        exact sm_bind eS1 (by rw [ite_eq_right hsafe]; exact eT)
      exact ⟨l, rs', ρ', eSh, le1.trans leT, RT, IT, lazeOK_final hs hgo eSh, frT, OT, Nat.le_trans bo1 boT,
        Nat.le_trans id1 idT, fun k hk => by rw [KT k hk, K1 k hk],
        fun i hi => by rw [sfT i (Nat.lt_of_lt_of_le hi id1), sf1 i hi], thT⟩
  | true =>
    simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨next, s1, e1, hrun⟩ := bind_some hrun
    obtain ⟨g1, eS, rfl⟩ := liftS_inv e1
    rw [hmi] at eS
    obtain ⟨nex2, s2, e2, hrun⟩ := bind_some hrun
    obtain ⟨g2, eP, rfl⟩ := liftS_inv e2
    obtain ⟨gol, rs1, ρ1, eS1, le1, R1, I1, okg, sof1, id1, bo1, fr1, O1⟩ :=
      hint_pre (K := K) hG hgo hI hfr hO hth hs.1 hsn eS eP
    obtain ⟨toke, sr, er, hrun⟩ := bind_some hrun
    obtain ⟨gr, eR, rfl⟩ := liftS_inv er
    have hbr : gr.bo = g2.bo := re_inv eR
    obtain ⟨epil, s3, e3, hrun⟩ := bind_some hrun
    obtain ⟨g3, eE, rfl⟩ := liftS_inv e3
    obtain ⟨rfl, hb3'⟩ := emit_inv eE
    have hb3 : g3.bo = gr.bo + 1 := hb3'
    clear hb3'
    obtain ⟨nexFol, s4, e4, hrun⟩ := bind_some hrun
    obtain ⟨nexFol', s5, e5, hrun⟩ := bind_some hrun
    obtain ⟨g5, eB, rfl⟩ := liftS_inv e5
    obtain ⟨lf, rsq, ρ', eS2, le2, R3, I3, ok3, fr3, O3, bo3, id3, K3, sf3, thF⟩ :=
      hint_fol (sC := ({ st with g := g3 } : GenSf TM)) (K := K) hQ R1 okg
        (I1.gen (g' := g3) (by show g2.bo ≤ g3.bo; omega))
        (fun x hx => ⟨by have := (fr1 x hx).1; show x.o < g3.bo; omega, (fr1 x hx).2⟩) O1
        (fun k hk => by have := hK k hk; show k.o < g3.bo; omega)
        (thOK_fresh (st := ({ ({ st with g := g2 } : GenSf TM) with g := gr } : GenSf TM)) (I1.gen (g' := gr) (by show g2.bo ≤ gr.bo; omega)).lab (by show gr.bo < g3.bo; omega)) e4 eB
    have bo3' : g3.bo ≤ g5.bo := bo3
    obtain ⟨prol, s6, e6, hrun⟩ := bind_some hrun
    obtain ⟨g6, eE6, rfl⟩ := liftS_inv e6
    obtain ⟨rfl, hb6'⟩ := emit_inv eE6
    have hb6 : g6.bo = g5.bo + 1 := hb6'
    clear hb6'
    obtain ⟨l, rs', ρ'', eL, leL, RL, IL, frL, OL, boL, idL, KL, sfL, thL⟩ :=
      walk_last (rs := ({ rsq with idg := rsq.idg + 1 } : Comp.RSt LS))
        (s := ({ ({ s4 with g := g5 } : GenSf TM) with g := g6 } : GenSf TM)) (K := K) hH
        (gS1 := GoalS.next thisL) (gL1 := CGoalL.next (Lazy.ofSure (lazyReg toke)) (jmp0 g5.bo))
        (GoalR.next _ (relB_sure rfl (fun _ => Iff.rfl) rfl)) (lazeOK_this _)
        (fun e he => absurd he List.not_mem_nil) R3 ok3 (I3.gen (g' := g6) (by show g5.bo ≤ g6.bo; omega))
        (fun x hx => ⟨by have := (fr3 x hx).1; show x.o < g6.bo; omega, (fr3 x hx).2⟩) O3
        (fun k hk => by have := hK k hk; show k.o < g6.bo; omega)
        (fun lb hlb => by
          rw [List.mem_singleton.1 hlb]
          exact thOK_fresh (st := ({ s4 with g := g5 } : GenSf TM)) I3.lab (by show g5.bo < g6.bo; omega)) hrun
    have boL' : g6.bo ≤ st'.g.bo := boL
    have idL' : rsq.idg + 1 ≤ rs'.idg := idL
    have eSh : runShape senv (Nomm.n11d tag h q body) gS rs = some (l, rs') := by
      rw [runShape]
      simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact sm_bind eS1 (sm_bind eS2 eL)
    refine ⟨l, rs', ρ'', eSh, (le1.trans le2).trans leL, RL, IL, lazeOK_final hs hgo eSh, frL, OL,
      by omega, by omega, fun k hk => by rw [KL k hk]; exact K3 k hk, fun i hi => ?_, thL⟩
    rw [sfL i (by show i < rsq.idg + 1; omega)]
    show sofsHas rsq.sofs i = _
    rw [sf3 i (by omega), sof1]

/-! ## The cases whose goal is consumed: `%1`, `%3`, `%4`, `%5`, `%12` -/

theorem StI.same {ρ : Rens} {rs : Comp.RSt LS} {s s' : GenSf TM} (h : StI ρ rs s) (hsofp : s'.sofp = s.sofp)
    (hbo : s.g.bo ≤ s'.g.bo) (hsoft : s'.soft = s.soft := by rfl) : StI ρ rs s' :=
  h.step (fun l q hq => by rw [hsofp] at hq; exact Nat.lt_of_lt_of_le (h.lab l q hq) hbo) hbo (Nat.le_refl _)
    h.fresh (KsS.of_eq hsoft)

/-- **An arm that consumes the entries of the goal** (frame `Frm`): the invariant, the ownership of the other
entries alive and what their labels name stay. -/
theorem eat_step {ρ : Rens} {rs : Comp.RSt LS} {z K : List (LazyEnt LS)} {st st' : GenSf TM} (hF : Frm z st st')
    (hks : KsS st st') (hI : StI ρ rs st) (hO : Own st.sofp (z ++ K)) (hK : ∀ k ∈ K, k.o < st.g.bo) :
    StI ρ rs st' ∧ Own st'.sofp K ∧ ∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o := by
  obtain ⟨O, Kf⟩ := own_step (res := []) hF hO hK (fun y hy => absurd hy List.not_mem_nil) (fun lb _ => by simp)
  exact ⟨hI.step hF.lab hF.bo (Nat.le_refl _) hI.fresh hks, O, Kf⟩

theorem blkE_nil_iff {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {A : List (LazeEnt LS)} {B : List (LazyEnt LS)}
    (h : BlkE sofs sofp ρ A B) : A = [] ↔ B = [] := by
  cases h with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | one e x _ _ _ _ _ _ _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | soft e blk c _ hne _ _ _ _ _ _ _ _ =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    exact absurd (List.append_eq_nil_iff.1 h).1 hne

theorem all_false_of {α : Type} (p : α → Bool) : ∀ (L : List α), (∀ x ∈ L, p x = false) → L.all p = L.isEmpty
  | [], _ => rfl
  | x :: r, h => by simp [List.all_cons, h x List.mem_cons_self]

/-- **`+laze-none-equivalent` against `+none-equivalent`** for needs related by blocks whose entries are not
empty. -/
theorem noneEq_rel {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {l : Laze LS} {z : Lazy LS}
    (R : RelB sofs sofp ρ l z) (okl : ∀ e ∈ l.ents, sureEmptyO e.sure = false)
    (okz : ∀ x ∈ z.ents, sureEmpty x.sure = false) : noneEq l = noneEquivalentL z := by
  unfold noneEq noneEquivalentL
  rw [sureEmptyO_eq R.ned R.lok, all_false_of _ _ okl, all_false_of _ _ okz]
  have hi : l.ents.isEmpty = z.ents.isEmpty := by
    have := blkE_nil_iff R.ents
    cases hl : l.ents with
    | nil => rw [this.1 hl]; rfl
    | cons a r =>
      cases hz : z.ents with
      | nil => rw [this.2 hz] at hl; cases hl
      | cons b r' => rfl
  rw [hi]

set_option maxHeartbeats 1600000 in
/-- **The sub-run from the need of one fresh register**, behind a step that consumed the goal. -/
theorem walk_reg {rpS : GoalS LS → SM LS (Laze LS)} {rp : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (hP : WalkF mine rpS rp) {r oc : Nat} {region : List Nat} {rs : Comp.RSt LS} {s1 sC st' : GenSf TM} {ρ : Rens}
    {nex : NextL LS} {K : List (LazyEnt LS)}
    (hrun : rp (CGoalL.next (Lazy.ofSure (lazyReg r)) (jmp0 oc)) region sC = some (nex, st'))
    (I1 : StI ρ rs s1) (O1 : Own s1.sofp K) (hK1 : ∀ k ∈ K, k.o < s1.g.bo) (hsofp : sC.sofp = s1.sofp)
    (hbo : s1.g.bo ≤ sC.g.bo) (hoc : ThOK sC oc) (hsoft : sC.soft = s1.soft := by rfl) :
    ∃ l rs' ρ', rpS (GoalS.next thisL) rs = some (l, rs') ∧ ρ.Le ρ' ∧ RelB rs'.sofs st'.sofp ρ' l nex.laz ∧
      StI ρ' rs' st' ∧ LazeOK rs'.idg l ∧
      (∀ x ∈ nex.laz.ents, x.o < st'.g.bo ∧ sureEmpty x.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ s1.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get s1.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there := by
  obtain ⟨l, rs', ρ', eS, le, R, I, ok, fr, O, bo, id, Kf, sf, th⟩ :=
    hP (GoalS.next thisL) (CGoalL.next (Lazy.ofSure (lazyReg r)) (jmp0 oc)) region rs sC st' ρ nex K
      (GoalR.next _ (relB_sure rfl (fun _ => Iff.rfl) rfl)) (lazeOK_this _) (I1.same hsofp hbo hsoft)
      (fun e he => absurd he List.not_mem_nil) (by show Own sC.sofp K; rw [hsofp]; exact O1)
      (fun k hk => Nat.lt_of_lt_of_le (hK1 k hk) hbo)
      (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact hoc) hrun
  exact ⟨l, rs', ρ', eS, le, R, I, ok, fr, O, Nat.le_trans hbo bo, id,
    fun k hk => (Kf k hk).trans (by rw [hsofp]), sf, th⟩

set_option maxHeartbeats 1600000 in
/-- **The case `%1`**: `+mede` of the goal's need; a constant under `%done` or `%pick`. -/
theorem walk_n1 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (k : Noun) :
    WalkAt senv env snd (Nomm.n1 k) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  have eSh : runShape senv (Nomm.n1 k) gS rs = some (noneL, rs) := by rw [runShape]; rfl
  cases hG with
  | @next l laz th R =>
    dsimp only at hrun
    obtain ⟨o, s1, e1, hrun⟩ := bind_some hrun
    have hrun' : some ((⟨Lazy.ofSure Sure.bunt, jmp0 o⟩ : NextL LS), s1) = some (nex, st') := hrun
    cases hrun'
    obtain ⟨F, rfl, hb, hno, ks⟩ := medeLS_frm hI.lab e1
    obtain ⟨I1, O1, K1⟩ := eat_step F ks hI hO hK
    exact ⟨noneL, rs, ρ, eSh, Rens.Le.refl ρ, relB_bunt BlkE.nil, I1, lazeOK_none _,
      fun e he => absurd he List.not_mem_nil, O1, F.bo, Nat.le_refl _, K1, fun _ _ => rfl, ⟨hb, hno⟩⟩
  | done =>
    dsimp only at hrun
    cases hmn : env.mine with
    | one =>
      rw [hmn] at hrun
      dsimp only at hrun
      obtain ⟨g1, e, rfl⟩ := liftS_inv hrun
      unfold runLC runLCG at e
      rw [runLCX.eq_def] at e
      dsimp only at e
      obtain ⟨r, ga, er, e⟩ := bindC_some e
      obtain ⟨o, gb, ee, e⟩ := bindC_some e
      have e' : some ((⟨Lazy.ofSure Sure.bunt, jmp0 o⟩ : NextL LS), gb) = some (nex, g1) := e
      cases e'
      have b1 := re_inv er
      obtain ⟨rfl, b2⟩ := emit_inv ee
      exact ⟨noneL, rs, ρ, eSh, Rens.Le.refl ρ, relB_bunt BlkE.nil, hI.gen (by omega), lazeOK_none _,
        fun e he => absurd he List.not_mem_nil, hO.right, by show st.g.bo ≤ g1.bo; omega, Nat.le_refl _,
        fun _ _ => rfl, fun _ _ => rfl, ⟨by show ga.bo < g1.bo; omega, labOK_none hI.lab ga.bo (by omega)⟩⟩
    | pair ra rb =>
      -- the constant of a function that returns in parts: `+done-next`, then `+mede` into the need of the parts
      rw [hmn] at hrun
      dsimp only at hrun
      obtain ⟨nx, s1, e1, hrun⟩ := bind_some hrun
      obtain ⟨g1, ed, rfl⟩ := liftS_inv e1
      obtain ⟨o, s2, e2, hrun⟩ := bind_some hrun
      have hrun' : some ((⟨Lazy.ofSure Sure.bunt, jmp0 o⟩ : NextL LS), s2) = some (nex, st') := hrun
      cases hrun'
      have ed' : simpleNextM (Rets.pair ra rb) (CGoalL.done : CGoalL LS) st.g = some (nx, g1) := ed
      obtain ⟨-, b1, en, -, -⟩ := simple_stepM (sofs := rs.sofs) (ρ := ρ) (gS := GoalS.done) GoalR.done
        (labOK_none hI.lab) hth ed'
      have I1 : StI ρ rs ({ st with g := g1 } : GenSf TM) := hI.gen b1
      obtain ⟨F, rfl, hb, hno, ks⟩ := medeLS_frm I1.lab e2
      obtain ⟨I2, O2, K2⟩ := eat_step F ks I1 (by rw [en]; exact hO) (fun k hk => by
        have := hK k hk
        show k.o < g1.bo
        omega)
      exact ⟨noneL, rs, ρ, eSh, Rens.Le.refl ρ, relB_bunt BlkE.nil, I2, lazeOK_none _,
        fun e he => absurd he List.not_mem_nil, O2, Nat.le_trans b1 F.bo, Nat.le_refl _, K2, fun _ _ => rfl,
        ⟨hb, hno⟩⟩
  | pick z o =>
    dsimp only at hrun
    obtain ⟨g1, e, rfl⟩ := liftS_inv hrun
    unfold runLC runLCG at e
    rw [runLCX.eq_def] at e
    dsimp only at e
    by_cases h0 : k = A 0
    · rw [ite_eq_left h0] at e
      have e' : some ((⟨Lazy.ofSure Sure.bunt, z⟩ : NextL LS), st.g) = some (nex, g1) := e
      cases e'
      exact ⟨noneL, rs, ρ, eSh, Rens.Le.refl ρ, relB_bunt BlkE.nil, hI, lazeOK_none _,
        fun e he => absurd he List.not_mem_nil, hO.right, Nat.le_refl _, Nat.le_refl _,
        fun _ _ => rfl, fun _ _ => rfl, hth _ List.mem_cons_self⟩
    · rw [ite_eq_right h0] at e
      by_cases h1 : k = A 1
      · rw [ite_eq_left h1] at e
        have e' : some ((⟨Lazy.ofSure Sure.bunt, o⟩ : NextL LS), st.g) = some (nex, g1) := e
        cases e'
        exact ⟨noneL, rs, ρ, eSh, Rens.Le.refl ρ, relB_bunt BlkE.nil, hI, lazeOK_none _,
          fun e he => absurd he List.not_mem_nil, hO.right, Nat.le_refl _, Nat.le_refl _,
          fun _ _ => rfl, fun _ _ => rfl, hth _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))⟩
      · rw [ite_eq_right h1] at e
        unfold bombL at e
        obtain ⟨o', gb, ee, e⟩ := bindC_some e
        have e' : some ((⟨Lazy.ofSure Sure.bunt, jmp0 o'⟩ : NextL LS), gb) = some (nex, g1) := e
        cases e'
        obtain ⟨rfl, hb⟩ := emit_inv ee
        exact ⟨noneL, rs, ρ, eSh, Rens.Le.refl ρ, relB_bunt BlkE.nil, hI.gen (by omega), lazeOK_none _,
          fun e he => absurd he List.not_mem_nil, hO.right, by show st.g.bo ≤ g1.bo; omega, Nat.le_refl _,
          fun _ _ => rfl, fun _ _ => rfl, thOK_fresh hI.lab (by omega)⟩

set_option maxHeartbeats 1600000 in
/-- **The case `%4`**: the goal's need is collapsed to an atom's register, the sub-run is from one register. -/
theorem walk_n4 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p : Nomm}
    (hp : WalkAt senv env snd p) : WalkAt senv env snd (Nomm.n4 p) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hP := hp hs
  have eSh : runShape senv (Nomm.n4 p) gS = runShape senv p (GoalS.next thisL) := by
    rw [runShape]
  rw [eSh]
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  cases hG with
  | done =>
    dsimp only at hrun
    cases hmn : env.mine with
    | pair ra rb =>
      -- an atom is no product of a function that returns in parts: `+run` crashes
      rw [hmn] at hrun
      have hrun' : (Option.none : Option (NextL LS × GenSf TM)) = some (nex, st') := hrun
      cases hrun'
    | one =>
    rw [hmn] at hrun
    dsimp only at hrun
    obtain ⟨pro, s1, e1, hrun⟩ := bind_some hrun
    obtain ⟨g1, f1, rfl⟩ := liftS_inv e1
    obtain ⟨arg, s2, e2, hrun⟩ := bind_some hrun
    obtain ⟨g2, f2, rfl⟩ := liftS_inv e2
    obtain ⟨o, s3, e3, hrun⟩ := bind_some hrun
    obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
    have b1 := re_inv f1
    have b2 : g2.bo = g1.bo := re_inv f2
    obtain ⟨rfl, b3'⟩ := emit_inv f3
    have b3 : g3.bo = g2.bo + 1 := b3'
    exact walk_reg hP hrun hI hO.right hK rfl (by show st.g.bo ≤ g3.bo; omega)
      ⟨by show g2.bo < g3.bo; omega, labOK_none hI.lab _ (by show st.g.bo ≤ g2.bo; omega)⟩
  | pick z o' =>
    dsimp only at hrun
    obtain ⟨pro, s1, e1, hrun⟩ := bind_some hrun
    obtain ⟨g1, f1, rfl⟩ := liftS_inv e1
    obtain ⟨arg, s2, e2, hrun⟩ := bind_some hrun
    obtain ⟨g2, f2, rfl⟩ := liftS_inv e2
    obtain ⟨o, s3, e3, hrun⟩ := bind_some hrun
    obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
    have b1 := re_inv f1
    have b2 : g2.bo = g1.bo := re_inv f2
    obtain ⟨rfl, b3'⟩ := emit_inv f3
    have b3 : g3.bo = g2.bo + 1 := b3'
    exact walk_reg hP hrun hI hO.right hK rfl (by show st.g.bo ≤ g3.bo; omega)
      ⟨by show g2.bo < g3.bo; omega, labOK_none hI.lab _ (by show st.g.bo ≤ g2.bo; omega)⟩
  | @next l laz th R =>
    dsimp only at hrun
    obtain ⟨a, s1, e1, hrun⟩ := bind_some hrun
    obtain ⟨F, ks⟩ := collapse_frm hI.lab (hth _ (List.mem_singleton.2 rfl)).2 e1
    obtain ⟨I1, O1, K1⟩ := eat_step F ks hI hO hK
    obtain ⟨⟨pro, th'⟩, s2, e2, hrun⟩ := bind_some hrun
    have mid : s2.sofp = s1.sofp ∧ s1.g.bo ≤ s2.g.bo ∧ s2.soft = s1.soft := by
      cases a with
      | some x =>
        have e2' : some (x, s1) = some ((pro, th'), s2) := e2
        cases e2'
        exact ⟨rfl, Nat.le_refl _, rfl⟩
      | none =>
        obtain ⟨r, sr, er, e2⟩ := bind_some e2
        obtain ⟨gr, fr', rfl⟩ := liftS_inv er
        by_cases ha : th.args = []
        · rw [ite_eq_left ha] at e2
          have e2' : some ((r, th.there), ({ s1 with g := gr } : GenSf TM)) = some ((pro, th'), s2) := e2
          cases e2'
          exact ⟨rfl, Nat.le_of_eq (re_inv fr').symm, rfl⟩
        · rw [ite_eq_right ha] at e2
          cases e2
    obtain ⟨arg, s3, e3, hrun⟩ := bind_some hrun
    obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
    obtain ⟨o, s4, e4, hrun⟩ := bind_some hrun
    obtain ⟨g4, f4, rfl⟩ := liftS_inv e4
    have b3 : g3.bo = s2.g.bo := re_inv f3
    obtain ⟨rfl, b4'⟩ := emit_inv f4
    have b4 : g4.bo = g3.bo + 1 := b4'
    have m2 := mid.2.1
    obtain ⟨l', rs', ρ', eS, le, R', I, ok, fr, O, bo, id, Kf, sf, th⟩ :=
      walk_reg hP hrun I1 O1 (fun k hk => Nat.lt_of_lt_of_le (hK k hk) F.bo) mid.1
        (by show s1.g.bo ≤ g4.bo; omega)
        ⟨by show g3.bo < g4.bo; omega, by
          show HoonMap.get s2.sofp g3.bo = Option.none
          rw [mid.1]
          exact labOK_none I1.lab _ (by omega)⟩ mid.2.2
    exact ⟨l', rs', ρ', eS, le, R', I, ok, fr, O, Nat.le_trans F.bo bo, id,
      fun k hk => (Kf k hk).trans (K1 k hk), sf, th⟩

set_option maxHeartbeats 1600000 in
/-- **The case `%3`**: a goal that asks nothing goes down as it is; else the goal's need is collapsed and the
sub-run is from one register. -/
theorem walk_n3 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p : Nomm}
    (hp : WalkAt senv env snd p) : WalkAt senv env snd (Nomm.n3 p) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hP := hp hs
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  cases hG with
  | done =>
    cases hmn : env.mine with
    | pair ra rb =>
      -- an atom is no product of a function that returns in parts: `+run` crashes
      rw [hmn] at hrun
      have hrun' : (Option.none : Option (NextL LS × GenSf TM)) = some (nex, st') := hrun
      cases hrun'
    | one =>
    rw [hmn] at hrun
    dsimp only at hrun
    have eSh : runShape senv (Nomm.n3 p) (GoalS.done : GoalS LS) = runShape senv p (GoalS.next thisL) := by
      rw [runShape]
      intro l h
      cases h
    rw [eSh]
    obtain ⟨⟨o0, o1⟩, s1, e1, hrun⟩ := bind_some hrun
    obtain ⟨g1, f1, rfl⟩ := liftS_inv e1
    have b1 : st.g.bo ≤ g1.bo := doneBlocks_bo _ _ _ f1
    obtain ⟨r, s2, e2, hrun⟩ := bind_some hrun
    obtain ⟨g2, f2, rfl⟩ := liftS_inv e2
    have b2 : g2.bo = g1.bo := re_inv f2
    obtain ⟨oc, s3, e3, hrun⟩ := bind_some hrun
    obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
    obtain ⟨rfl, b3'⟩ := emit_inv f3
    have b3 : g3.bo = g2.bo + 1 := b3'
    exact walk_reg hP hrun hI hO.right hK rfl (by show st.g.bo ≤ g3.bo; omega)
      ⟨by show g2.bo < g3.bo; omega, labOK_none hI.lab _ (by show st.g.bo ≤ g2.bo; omega)⟩
  | pick z o' =>
    have eSh : runShape senv (Nomm.n3 p) (GoalS.pick : GoalS LS) = runShape senv p (GoalS.next thisL) := by
      rw [runShape]
      intro l h
      cases h
    rw [eSh]
    dsimp only at hrun
    obtain ⟨r, s2, e2, hrun⟩ := bind_some hrun
    obtain ⟨g2, f2, rfl⟩ := liftS_inv e2
    have b2 : g2.bo = st.g.bo := re_inv f2
    obtain ⟨oc, s3, e3, hrun⟩ := bind_some hrun
    obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
    obtain ⟨rfl, b3'⟩ := emit_inv f3
    have b3 : g3.bo = g2.bo + 1 := b3'
    exact walk_reg hP hrun hI hO.right hK rfl (by show st.g.bo ≤ g3.bo; omega)
      ⟨by show g2.bo < g3.bo; omega, labOK_none hI.lab _ (by show st.g.bo ≤ g2.bo; omega)⟩
  | @next l laz th R =>
    have hne : noneEq l = noneEquivalentL laz :=
      noneEq_rel R (fun e he => (hgo.ent e he).2.1) (fun x hx => (hfr x hx).2)
    dsimp only at hrun
    by_cases hn : noneEquivalentL laz = true
    · rw [ite_eq_left hn] at hrun
      have eSh : runShape senv (Nomm.n3 p) (GoalS.next l) = runShape senv p (GoalS.next l) := by
        rw [runShape]
        rw [ite_eq_left (by rw [hne]; exact hn)]
      rw [eSh]
      exact hP (GoalS.next l) (CGoalL.next laz th) region rs st st' ρ nex K (GoalR.next th R) hgo hI hfr hO hK
        hth hrun
    · rw [ite_eq_right hn] at hrun
      have eSh : runShape senv (Nomm.n3 p) (GoalS.next l) = runShape senv p (GoalS.next thisL) := by
        rw [runShape]
        rw [ite_eq_right (by rw [hne]; exact hn)]
      rw [eSh]
      obtain ⟨a, s1, e1, hrun⟩ := bind_some hrun
      obtain ⟨F, ks⟩ := collapse_frm hI.lab (hth _ (List.mem_singleton.2 rfl)).2 e1
      obtain ⟨I1, O1, K1⟩ := eat_step F ks hI hO hK
      cases a with
      | none =>
        have hrun' : (Option.none : Option (NextL LS × GenSf TM)) = some (nex, st') := hrun
        cases hrun'
      | some x =>
        obtain ⟨r, o⟩ := x
        dsimp only at hrun
        obtain ⟨⟨z, o'⟩, s2, e2, hrun⟩ := bind_some hrun
        obtain ⟨g2, f2, rfl⟩ := liftS_inv e2
        have b2 : s1.g.bo ≤ g2.bo := forl_bo _ _ _ _ _ f2
        obtain ⟨r', s3, e3, hrun⟩ := bind_some hrun
        obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
        have b3 : g3.bo = g2.bo := re_inv f3
        obtain ⟨oc, s4, e4, hrun⟩ := bind_some hrun
        obtain ⟨g4, f4, rfl⟩ := liftS_inv e4
        obtain ⟨rfl, b4'⟩ := emit_inv f4
        have b4 : g4.bo = g3.bo + 1 := b4'
        obtain ⟨l', rs', ρ', eS, le, R', I, ok, fr, O, bo, id, Kf, sf, th'⟩ :=
          walk_reg hP hrun I1 O1 (fun k hk => Nat.lt_of_lt_of_le (hK k hk) F.bo) rfl
            (by show s1.g.bo ≤ g4.bo; omega)
            ⟨by show g3.bo < g4.bo; omega, labOK_none I1.lab _ (by show s1.g.bo ≤ g3.bo; omega)⟩
        exact ⟨l', rs', ρ', eS, le, R', I, ok, fr, O, Nat.le_trans F.bo bo, id,
          fun k hk => (Kf k hk).trans (K1 k hk), sf, th'⟩

set_option maxHeartbeats 1600000 in
/-- **The case `%5`**: the goal's need is collapsed, then the two sub-runs from one register each. -/
theorem walk_n5 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm}
    (hc : env.cod = senv.pure) (hp : WalkAt senv env snd p) (hq : WalkAt senv env snd q) :
    WalkAt senv env snd (Nomm.n5 p q) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hP := hp hs.1
  have hQ := hq hs.2
  have hcp : hinted env.cod p = hinted senv.pure p := by rw [hc]
  have hhp := Total.ShOK.hinted hs.1
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  obtain ⟨rp, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨g1, f1, rfl⟩ := liftS_inv e1
  obtain ⟨rq, s2, e2, hrun⟩ := bind_some hrun
  obtain ⟨g2, f2, rfl⟩ := liftS_inv e2
  have b1 := re_inv f1
  have b2 : g2.bo = g1.bo := re_inv f2
  obtain ⟨o, sB, eo, hrun⟩ := bind_some hrun
  have key : StI ρ rs sB → Own sB.sofp K → (∀ k ∈ K, HoonMap.get sB.sofp k.o = HoonMap.get st.sofp k.o) →
      st.g.bo ≤ sB.g.bo → ThOK sB o →
      ∃ l rs' ρ', runShape senv (Nomm.n5 p q) gS rs = some (l, rs') ∧ ρ.Le ρ' ∧
        RelB rs'.sofs st'.sofp ρ' l nex.laz ∧ StI ρ' rs' st' ∧ LazeOK rs'.idg l ∧
        (∀ x ∈ nex.laz.ents, x.o < st'.g.bo ∧ sureEmpty x.sure = false) ∧
        Own st'.sofp (nex.laz.ents ++ K) ∧ st.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
        (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o) ∧
        (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) ∧ ThOK st' nex.th.there := by
    intro IB OB KB bB tB
    obtain ⟨l, rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN, thN⟩ :=
      walk_bin (senv := senv) (y := p) (g1 := thisL) (g2 := thisL) (z1 := lazyReg rp) (z2 := lazyReg rq)
        hP hQ hcp hhp (fun _ _ _ => relB_sure rfl (fun _ => Iff.rfl) rfl)
        (fun _ _ _ => relB_sure rfl (fun _ => Iff.rfl) rfl) lazeOK_this lazeOK_this IB OB
        (fun k hk => Nat.lt_of_lt_of_le (hK k hk) bB) tB hrun
    have eS : runShape senv (Nomm.n5 p q) gS rs = some (l, rs') := by
      rw [runShape]
      exact eN
    exact ⟨l, rs', ρ', eS, le, RN, IN, lazeOK_final hs hgo eS, frN, ON, Nat.le_trans bB boN, idN,
      fun k hk => (KN k hk).trans (KB k hk), sfN, thN⟩
  cases hG with
  | pick z o' =>
    dsimp only at eo
    obtain ⟨g3, f3, rfl⟩ := liftS_inv eo
    obtain ⟨rfl, b3'⟩ := emit_inv f3
    have b3 : g3.bo = g2.bo + 1 := b3'
    exact key (hI.same rfl (by show st.g.bo ≤ g3.bo; omega)) hO.right (fun _ _ => rfl)
      (by show st.g.bo ≤ g3.bo; omega)
      ⟨by show g2.bo < g3.bo; omega, labOK_none hI.lab _ (by show st.g.bo ≤ g2.bo; omega)⟩
  | done =>
    dsimp only at eo
    cases hmn : env.mine with
    | pair ra rb =>
      -- an atom is no product of a function that returns in parts: `+run` crashes
      rw [hmn] at eo
      have hrun' : (Option.none : Option (Nat × GenSf TM)) = some (o, sB) := eo
      cases hrun'
    | one =>
    rw [hmn] at eo
    dsimp only at eo
    obtain ⟨⟨o0, o1⟩, s3, e3, eo⟩ := bind_some eo
    obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
    have b3 : g2.bo ≤ g3.bo := doneBlocks_bo _ _ _ f3
    obtain ⟨g4, f4, rfl⟩ := liftS_inv eo
    obtain ⟨rfl, b4'⟩ := emit_inv f4
    have b4 : g4.bo = g3.bo + 1 := b4'
    exact key (hI.same rfl (by show st.g.bo ≤ g4.bo; omega)) hO.right (fun _ _ => rfl)
      (by show st.g.bo ≤ g4.bo; omega)
      ⟨by show g3.bo < g4.bo; omega, labOK_none hI.lab _ (by show st.g.bo ≤ g3.bo; omega)⟩
  | @next l laz th R =>
    dsimp only at eo
    obtain ⟨a, s3, e3, eo⟩ := bind_some eo
    have IA : StI ρ rs ({ ({ st with g := g1 } : GenSf TM) with g := g2 } : GenSf TM) :=
      hI.same rfl (by show st.g.bo ≤ g2.bo; omega)
    obtain ⟨F, ks⟩ := collapse_frm IA.lab (hth _ (List.mem_singleton.2 rfl)).2 e3
    obtain ⟨I1, O1, K1⟩ := eat_step F ks IA hO (fun k hk => by have := hK k hk; show k.o < g2.bo; omega)
    have fb : g2.bo ≤ s3.g.bo := F.bo
    cases a with
    | none =>
      dsimp only at eo
      by_cases ha : th.args = []
      · rw [ite_eq_left ha] at eo
        obtain ⟨g4, f4, rfl⟩ := liftS_inv eo
        obtain ⟨rfl, b4'⟩ := emit_inv f4
        have b4 : g4.bo = s3.g.bo + 1 := b4'
        exact key (I1.same rfl (by show s3.g.bo ≤ g4.bo; omega)) O1 K1 (by show st.g.bo ≤ g4.bo; omega)
          ⟨by show s3.g.bo < g4.bo; omega, labOK_none I1.lab _ (Nat.le_refl _)⟩
      · rw [ite_eq_right ha] at eo
        cases eo
    | some x =>
      obtain ⟨r, o''⟩ := x
      dsimp only at eo
      obtain ⟨⟨z, oz⟩, s4, e4, eo⟩ := bind_some eo
      obtain ⟨g4, f4, rfl⟩ := liftS_inv e4
      have b4 : s3.g.bo ≤ g4.bo := forl_bo _ _ _ _ _ f4
      obtain ⟨g5, f5, rfl⟩ := liftS_inv eo
      obtain ⟨rfl, b5'⟩ := emit_inv f5
      have b5 : g5.bo = g4.bo + 1 := b5'
      exact key (I1.same rfl (by show s3.g.bo ≤ g5.bo; omega)) O1 K1 (by show st.g.bo ≤ g5.bo; omega)
        ⟨by show g4.bo < g5.bo; omega, labOK_none I1.lab _ (by show s3.g.bo ≤ g4.bo; omega)⟩

set_option maxHeartbeats 1600000 in
/-- **The case `%12`**: the goal made simple, `+kerf` of its need, then the two sub-runs from one register
each. -/
theorem walk_n12 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm}
    (hc : env.cod = senv.pure) (hmi : env.mine = senv.mine) (hp : WalkAt senv env snd p) (hq : WalkAt senv env snd q) :
    WalkAt senv env snd (Nomm.n12 p q) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  have hP := hp hs.1
  have hQ := hq hs.2
  have hcp : hinted env.cod p = hinted senv.pure p := by rw [hc]
  have hhp := Total.ShOK.hinted hs.1
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  obtain ⟨next, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨g1, eS, rfl⟩ := liftS_inv e1
  obtain ⟨R, b1, en, tb, tn⟩ := simple_stepM hG (labOK_none hI.lab) hth eS
  rw [hmi] at R
  obtain ⟨⟨out, pro⟩, s2, e2, hrun⟩ := bind_some hrun
  have IA : StI ρ rs ({ st with g := g1 } : GenSf TM) := hI.gen b1
  obtain ⟨F, -, -, -, ks⟩ := kerfS_frm IA.lab e2
  have hO' : Own st.sofp (next.laz.ents ++ K) := by rw [en]; exact hO
  obtain ⟨I1, O1, K1⟩ := eat_step F ks IA hO' (fun k hk => by have := hK k hk; show k.o < g1.bo; omega)
  have fb : g1.bo ≤ s2.g.bo := F.bo
  obtain ⟨rPath, s3, e3, hrun⟩ := bind_some hrun
  obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
  obtain ⟨rRef, s4, e4, hrun⟩ := bind_some hrun
  obtain ⟨g4, f4, rfl⟩ := liftS_inv e4
  obtain ⟨oSpy, s5, e5, hrun⟩ := bind_some hrun
  obtain ⟨g5, f5, rfl⟩ := liftS_inv e5
  have b3 : g3.bo = s2.g.bo := re_inv f3
  have b4 : g4.bo = g3.bo := re_inv f4
  obtain ⟨rfl, b5'⟩ := emit_inv f5
  have b5 : g5.bo = g4.bo + 1 := b5'
  obtain ⟨l, rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN, thN⟩ :=
    walk_bin (senv := senv) (y := p) (g1 := thisL) (g2 := thisL) (z1 := lazyReg rRef) (z2 := lazyReg rPath)
      (sB := ({ ({ ({ s2 with g := g3 } : GenSf TM) with g := g4 } : GenSf TM) with g := g5 } : GenSf TM))
      (th2 := jmp0 g4.bo) hP hQ hcp hhp (fun _ _ _ => relB_sure rfl (fun _ => Iff.rfl) rfl)
      (fun _ _ _ => relB_sure rfl (fun _ => Iff.rfl) rfl) lazeOK_this lazeOK_this
      (I1.same rfl (by show s2.g.bo ≤ g5.bo; omega)) O1
      (fun k hk => by have := hK k hk; show k.o < g5.bo; omega)
      ⟨by show g4.bo < g5.bo; omega, labOK_none I1.lab _ (by show s2.g.bo ≤ g4.bo; omega)⟩ hrun
  have boN' : g5.bo ≤ st'.g.bo := boN
  have eSh : runShape senv (Nomm.n12 p q) gS rs = some (l, rs') := by
    rw [runShape]
    exact eN
  exact ⟨l, rs', ρ', eSh, le, RN, IN, lazeOK_final hs hgo eSh, frN, ON, by omega, idN,
    fun k hk => (KN k hk).trans (K1 k hk), sfN, thN⟩

/-! ## The case `%7` -/

/-- **`%7`**: the walk of the second formula, then the walk of the first toward what it handed back. -/
theorem walk_n7 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm}
    (hp : WalkAt senv env snd p) (hq : WalkAt senv env snd q) : WalkAt senv env snd (Nomm.n7 p q) := by
  intro hs gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hth hrun
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  obtain ⟨nexq, s1, e1, e2⟩ := bind_some hrun
  obtain ⟨hsP, hsQ⟩ := hs
  obtain ⟨l1, rs1, ρ1, r1, le1, R1, I1, ok1, fr1, O1, bo1, id1, K1, sf1, th1⟩ :=
    hq hsQ gS gL region rs st s1 ρ nexq K hG hgo hI hfr hO hK hth e1
  obtain ⟨l2, rs2, ρ2, r2, le2, R2, I2, ok2, fr2, O2, bo2, id2, K2, sf2, th2⟩ :=
    hp hsP (GoalS.next l1) nexq.goal region rs1 s1 st' ρ1 nex K (GoalR.next nexq.th R1) ok1 I1 fr1 O1
      (fun k hk => Nat.lt_of_lt_of_le (hK k hk) bo1)
      (fun lb hlb => by rw [List.mem_singleton.1 hlb]; exact th1) e2
  refine ⟨l2, rs2, ρ2, ?_, le1.trans le2, R2, I2, ok2, fr2, O2, Nat.le_trans bo1 bo2, Nat.le_trans id1 id2,
    fun k hk => by rw [K2 k hk, K1 k hk], fun i hi => by rw [sf2 i (Nat.lt_of_lt_of_le hi id1), sf1 i hi], th2⟩
  rw [runShape]
  exact sm_bind r1 r2

/-! ## The top: (SHAPE-SIM) at one compile from the law of the walk -/

/-- The two states at the start of a compile are under the invariant, with the empty renaming. -/
theorem stI_start : StI ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False⟩ (rsSt0 : Comp.RSt LS)
    (GenSf.ofGen (gen0 : Comp.Gen TM)) := by
  refine ⟨fun l q hq => ?_, fun i _ => ?_, ⟨fun h => h.elim, fun h => h.elim⟩, ⟨fun h => h.elim, fun h => h.elim⟩,
    fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim, fun x _ => HoonMap.get_empty x⟩
  · rw [show HoonMap.get (GenSf.ofGen (gen0 : Comp.Gen TM)).sofp l = Option.none from HoonMap.get_empty l] at hq
    cases hq
  · unfold sofsHas
    have h0 : ∀ x, x ∉ HoonSet.toList (rsSt0 : Comp.RSt LS).sofs := fun x => HoonSet.mem_empty x
    cases hc : (HoonSet.toList (rsSt0 : Comp.RSt LS).sofs).contains i with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.1 hc) (h0 i)

/-- **(SHAPE-SIM) at one compile from the law of the walk at its nomm**, and (S-STATIC) of the nomm (the premise under
which the sweep compile returns). -/
theorem simAt_of_walk {T : Tab} {scc : List Bell} {ml : Tbl NeedOrd} {c : Cache} {b : Bell} {nm : Nomm}
    {r : MemRes LS} {st : GenSf TM} {mi : Rets} (hs : Total.ShOK ((senvOf T scc ml [] c).withMine mi) nm)
    (hw : WalkAt ((senvOf T scc ml [] c).withMine mi) ((envOf T scc ml [] c).withMine mi) (sndOf T.code) nm)
    (hm : memberRes ((envOf T scc ml [] c).withMine mi) (sndOf T.code) nm b.less hel fre = some (r, st)) :
    ∃ rs, sweepRes ((senvOf T scc ml [] c).withMine mi) true nm b.less hel fre = some rs ∧ WaySum rs.l r.laz := by
  cases hless : b.less with
  | void => rw [hless] at hm; cases hm
  | mk cape dat =>
    rw [hless] at hm
    obtain ⟨rsw, hsw, -⟩ := sweepRes_ret (senv := ((senvOf T scc ml [] c).withMine mi)) (nm := nm) true
      (less := Sock.mk cape dat) (fun e => by cases e) hs
    refine ⟨rsw, hsw, ?_⟩
    unfold memberRes at hm
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hm
    obtain ⟨⟨nex, g1⟩, hrun, ⟨⟨nedF, laz, o⟩, g2⟩, hc, bak, hbak, sur', -, rfl, -⟩ := hm
    have hrun' : runLCS2 ((envOf T scc ml [] c).withMine mi) (sndOf T.code) nm CGoalL.done []
        (GenSf.ofGen gen0) = some (nex, g1) := by
      unfold runModel at hrun
      simpa using hrun
    obtain ⟨l, rs', ρ', hshape, -, R, I, -⟩ := hw hs
      GoalS.done CGoalL.done [] rsSt0 (GenSf.ofGen gen0) g1 _ nex [] GoalR.done (lazeOK_done _ _) stI_start
      (fun x hx => by simp [gEnts] at hx) (fun lb p _ => by simp [gEnts]) (fun k hk => nomatch hk)
      (fun lb hlb => absurd hlb List.not_mem_nil) hrun'
    have hlaz : laz = nex.laz := by
      unfold collapseShapeS at hc
      split at hc
      · cases hc
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hc
        obtain ⟨ord, -, ⟨nedF', g'⟩, -, ⟨-, rfl, -⟩, -⟩ := hc
        rfl
    have hl : rsw.l = l := by
      unfold sweepRes at hsw
      simp only [ite_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsw
      obtain ⟨⟨l', st1⟩, hl', col, -, shape, -, sur, -, rfl⟩ := hsw
      rw [hshape] at hl'
      exact (Prod.mk.inj (Option.some.inj hl')).1.symm
    show WaySum rsw.l laz
    rw [hl, hlaz]
    exact relB_waySum I.mf1 R

end Drv
end Formalization.SkaModel.RunSpec
