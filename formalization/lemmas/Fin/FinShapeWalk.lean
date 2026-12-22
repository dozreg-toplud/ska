import lemmas.Fin.FinShapeOwn
import lemmas.Fin.FinShapeBake
import lemmas.Total.ShapeRun

/-!
# The walk: `+run-shape` against `+run`, the invariant and the law by cases (track FIN, run thirteen, task 3)

The step laws of the arms (`into_rel`, `split_rel`, `from_rel`, `copy_rel`, `past_rel`, `pastIf_rel`, `bound_rel`,
`sect_rel`, `fork_rel`, `lerf_rel_blocks`) relate one step of `+run-shape` to one step of `+run`.  This file states
what the two walks keep between the steps, and the law of the walk AT ONE NOMM in the form that composes:

* `Own` (`FinShapeOwn.lean`): a soft label is the label of at most one entry among the needs alive at once;
* `GoalR`: the goals are related (`%pick` against `%pick`, `%done` against `%done`, a `laze` against a lazy need
  related by blocks);
* `StI`: the invariant of the two states under the renaming of the compile: every soft label is below `bo-gen`
  (`LabOK`), no identifier from `id-gen` up is in `sofs.gen`, the renamings of the blocks and of the forks are one
  to one and below `id-gen` / `bo-gen`;
* **`WalkAt senv env snd nm`**: where `+run` returns on `nm` from related goals and states, `+run-shape` returns,
  the renaming GROWS (`Rens.Le`), the results are related by blocks, the invariant holds behind, and THE FRAME:
  the entries `K` of the other needs alive (any list of entries with labels below `bo-gen` that share no soft
  label with the goal) keep their soft labels as they were and share none with the result.  The shape side's
  own invariant is the totality track's `LazeOK` (`lemmas/Total/ShapeRun.lean`), under its (S-STATIC) `ShOK`.

PROVED here: `simSum_of_walk`: `SimSum T` from `WalkAt` at every nomm of the table (and (S-STATIC) for the sweep's
return), so the statement of the walk is enough at the top; `walk_n7`: the case `%7` from the law at the two
sub-nomms, which is the composition of two runs with nothing between.

NOT PROVED here: `WalkAt` at the other cases.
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

/-- **The invariant of the two states** under the renaming of the compile. -/
structure StI (ρ : Rens) (rs : Comp.RSt LS) (st : GenSf TM) : Prop where
  lab : LabOK st
  fresh : ∀ i, rs.idg ≤ i → sofsHas rs.sofs i = false
  mo1 : Ren1 ρ.mo
  mf1 : Ren1 ρ.mf
  mob : ∀ a b, ρ.mo a b → a < rs.idg ∧ b < st.g.bo
  mfb : ∀ a b, ρ.mf a b → a < rs.idg ∧ b < st.g.bo
  msb : ∀ a b, ρ.ms a b → a < rs.idg

/-- **The law of the walk for a pair of runs**, in the form that composes. -/
def WalkF (rS : GoalS LS → SM LS (Laze LS)) (rL : CGoalL LS → List Nat → CMS TM (NextL LS)) : Prop :=
  ∀ (gS : GoalS LS) (gL : CGoalL LS) (region : List Nat) (rs : Comp.RSt LS) (st st' : GenSf TM) (ρ : Rens)
    (nex : NextL LS) (K : List (LazyEnt LS)),
    GoalR rs.sofs st.sofp ρ gS gL → LazeOK rs.idg (simpleS gS) → StI ρ rs st →
    (∀ x ∈ gEnts gL, x.o < st.g.bo ∧ sureEmpty x.sure = false) →
    Own st.sofp (gEnts gL ++ K) → (∀ k ∈ K, k.o < st.g.bo) →
    rL gL region st = some (nex, st') →
    ∃ l rs' ρ', rS gS rs = some (l, rs') ∧ ρ.Le ρ' ∧ RelB rs'.sofs st'.sofp ρ' l nex.laz ∧
      StI ρ' rs' st' ∧ LazeOK rs'.idg l ∧
      (∀ x ∈ nex.laz.ents, x.o < st'.g.bo ∧ sureEmpty x.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ st.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i)

/-- **The law of the walk at one nomm**: under (S-STATIC) of the nomm, for every `sup`. -/
def WalkAt (senv : ShapeEnv) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ (sup : Option Nomm), Total.ShOK senv nm → Total.SupOK senv sup →
    WalkF (runShape senv sup nm) (runLCS2 env snd sup nm)

/-! ## Small steps -/

/-- What a step of the totality track's `SR` says of the value the step returns. -/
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

theorem labOK_none {st : GenSf TM} (h : LabOK st) (lb : Nat) (hl : st.g.bo ≤ lb) :
    HoonMap.get st.sofp lb = Option.none := by
  cases hs : HoonMap.get st.sofp lb with
  | none => rfl
  | some q => exact absurd (h lb q hs) (Nat.not_lt.2 hl)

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
    (hfresh : ∀ i, rs'.idg ≤ i → sofsHas rs'.sofs i = false) : StI ρ rs' st' :=
  ⟨hlab, hfresh, h.mo1, h.mf1, fun a b hab => by have := h.mob a b hab; omega,
    fun a b hab => by have := h.mfb a b hab; omega, fun a b hab => by have := h.msb a b hab; omega⟩

theorem StI.gen {ρ : Rens} {rs : Comp.RSt LS} {st : GenSf TM} (h : StI ρ rs st) {g' : Gen TM}
    (hbo : st.g.bo ≤ g'.bo) : StI ρ rs { st with g := g' } :=
  h.step (fun l q hq => by
    have := h.lab l q hq
    show l < g'.bo
    omega) hbo (Nat.le_refl _) h.fresh

/-- The invariant with the fresh pair of an identifier and a block. -/
theorem StI.addMo {ρ : Rens} {rs rs' : Comp.RSt LS} {st st' : GenSf TM} (h : StI ρ rs st)
    (hid : rs'.idg = rs.idg + 1) (hsofs : rs'.sofs = rs.sofs) (hbo : st'.g.bo = st.g.bo + 1)
    (hsofp : st'.sofp = st.sofp) : StI (ρ.addMo rs.idg st.g.bo) rs' st' := by
  refine ⟨fun l q hq => ?_, fun i hi => ?_, ⟨@fun a b b' h1 h2 => ?_, @fun a a' b h1 h2 => ?_⟩, h.mf1,
    fun a b hab => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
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
    {rs : Comp.RSt LS} {st : GenSf TM} {l : Laze LS} {nex nex' : NextL LS} {g' : Gen TM}
    (hI : StI ρ rs st) (hR : RelB rs.sofs st.sofp ρ l nex.laz) (hcod : hinted cod nom = hinted senv.pure nom)
    (hrun : pastL cod nex nom region st.g = some (nex', g')) :
    ∃ l' rs' ρ' pre, lazePast senv l nom rs = some (l', rs') ∧ ρ.Le ρ' ∧ RelB rs'.sofs st.sofp ρ' l' nex'.laz ∧
      StI ρ' rs' { st with g := g' } ∧ rs'.sofs = rs.sofs ∧ rs.idg ≤ rs'.idg ∧ st.g.bo ≤ g'.bo ∧
      nex'.laz.ents = pre ++ nex.laz.ents ∧
      ∀ y ∈ pre, y.o = st.g.bo ∧ st.g.bo < g'.bo ∧ sureEmpty y.sure = false := by
  obtain ⟨l', rs', e, R, hsof, alt⟩ := past_rel (env := senv) (ρ := ρ.addMo rs.idg st.g.bo)
    (hR.move (ρ.le_addMo _ _) (fun _ _ => rfl) (fun _ _ => rfl)) hcod (hI.fresh _ (Nat.le_refl _))
    (labOK_none hI.lab _ (Nat.le_refl _)) (Or.inr ⟨rfl, rfl⟩) hrun
  rcases alt with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hid, hbo, pre, epre, hpre⟩
  · exact ⟨_, _, ρ, [], e, Rens.Le.refl ρ, hR, hI, rfl, Nat.le_refl _, Nat.le_refl _, rfl,
      fun y hy => absurd hy List.not_mem_nil⟩
  · refine ⟨l', rs', _, pre, e, ρ.le_addMo _ _, ?_, hI.addMo hid hsof hbo rfl, hsof, by omega, by omega, epre,
      fun y hy => ⟨(hpre y hy).1, by omega, (hpre y hy).2⟩⟩
    rw [hsof]
    exact R

/-! ## The node of two sub-runs: the halves of a goal -/

set_option maxHeartbeats 1600000 in
/-- **The two halves of a goal** (a cell under `%next`, the case `%10`): `+past` of the first half, the run of the
second, `+past`, the run of the first, `+copy`. -/
theorem walk_node {senv : ShapeEnv} {env : CallEnv} {x y : Nomm}
    {r1S r2S : GoalS LS → SM LS (Laze LS)} {r1 r2 : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (h1 : WalkF r1S r1) (h2 : WalkF r2S r2)
    (hcx : hinted env.cod x = hinted senv.pure x) (hcy : hinted env.cod y = hinted senv.pure y)
    (hx : ∃ b, hinted senv.pure x = some b) (hy : ∃ b, hinted senv.pure y = some b)
    {lh lt : Laze LS} {hed tel : Lazy LS} {th0 : Jmp} {region : List Nat} {rs : Comp.RSt LS}
    {sB st' : GenSf TM} {ρ : Rens} {nex : NextL LS} {K : List (LazyEnt LS)}
    (Rh : RelB rs.sofs sB.sofp ρ lh hed) (Rt : RelB rs.sofs sB.sofp ρ lt tel)
    (okh : LazeOK rs.idg lh) (okt : LazeOK rs.idg lt) (hI : StI ρ rs sB)
    (hfr : ∀ e ∈ hed.ents ++ tel.ents, e.o < sB.g.bo ∧ sureEmpty e.sure = false)
    (hO : Own sB.sofp ((hed.ents ++ tel.ents) ++ K)) (hK : ∀ k ∈ K, k.o < sB.g.bo)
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
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) := by
  obtain ⟨nexh, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨gH, eP1, rfl⟩ := liftS_inv e1
  obtain ⟨nex2, s2, e2, hrun⟩ := bind_some hrun
  obtain ⟨nex2', s3, e3, hrun⟩ := bind_some hrun
  obtain ⟨g3, eP3, rfl⟩ := liftS_inv e3
  obtain ⟨nex1, s4, e4, hrun⟩ := bind_some hrun
  -- `+past` of the first half
  obtain ⟨lh', rs1, ρ1, pre1, eS1, le1, Rh1, I1, sof1, id1, bo1, ents1, hpre1⟩ :=
    past_step (senv := senv) hI Rh hcx eP1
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
  obtain ⟨l2, rs2, ρ2, eS2, le2, R2, I2, ok2, fr2, O2, bo2, id2, K2, sf2⟩ :=
    h2 (GoalS.next lt) (CGoalL.next tel nexh.th) region rs1 ({ sB with g := gH } : GenSf TM) s2 ρ1 nex2 (nexh.laz.ents ++ K)
      (GoalR.next _ Rt1) (okt.mono id1) I1
      (fun e he => ⟨Nat.lt_of_lt_of_le (hfr e (List.mem_append_right _ he)).1 bo1,
        (hfr e (List.mem_append_right _ he)).2⟩)
      O1 (fun k hk => by
        rcases List.mem_append.1 hk with hk | hk
        · exact (frh k hk).1
        · exact Nat.lt_of_lt_of_le (hK k hk) bo1) e2
  have b2' : gH.bo ≤ s2.g.bo := bo2
  have Rh2 : RelB rs2.sofs s2.sofp ρ2 lh' nexh.laz := Rh1.move le2
    (fun e he => sf2 e.o (okh1.ent e he).2.2) (fun e he => K2 e (List.mem_append_left _ he))
  -- `+past` of what it handed back
  obtain ⟨l2', rs3, ρ3, pre3, eS3, le3, R3, I3, sof3, id3, bo3, ents3, hpre3⟩ :=
    past_step (senv := senv) I2 R2 hcy eP3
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
  obtain ⟨l1, rs4, ρ4, eS4, le4, R1, I4, ok1, fr1, O4, bo4, id4, K4, sf4⟩ :=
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
          omega) e4
  have b4' : g3.bo ≤ s4.g.bo := bo4
  have R3' : RelB rs4.sofs s4.sofp ρ4 l2' nex2'.laz := R3.move le4
    (fun e he => sf4 e.o (ok3.ent e he).2.2) (fun e he => K4 e (List.mem_append_left _ he))
  -- `+copy`
  unfold copyLS at hrun
  obtain ⟨o, s5, e5, hrun⟩ := bind_some hrun
  obtain ⟨g5, eE, rfl⟩ := liftS_inv e5
  obtain ⟨laz, s6, e6, hrun⟩ := bind_some hrun
  have hrun' : some ((⟨laz, jmp0 o⟩ : NextL LS), s6) = some (nex, st') := hrun
  cases hrun'
  obtain ⟨_, hb5⟩ := emit_inv eE
  obtain ⟨l, eC, RC, sofC, _, boC, entsC⟩ := copy_rel I4.mo1 I4.mf1 (sofs := rs4.sofs)
    (st := { s4 with g := g5 }) R1 R3' ⟨ok1.sure.1, fun e he => (ok1.ent e he).1.1⟩
    ⟨ok3.sure.1, fun e he => (ok3.ent e he).1.1⟩ e6
  have boC' : st'.g.bo = g5.bo := boC
  have sofC' : st'.sofp = s4.sofp := sofC
  have O5 : Own st'.sofp (laz.ents ++ K) := copy_own (st := { s4 with g := g5 }) sofC (by
    intro lb p hs
    have := O4 lb p hs
    simp only [List.map_append, List.count_append] at this ⊢
    omega) e6
  refine ⟨l, rs4, ρ4, ?_, (le1.trans le2).trans (le3.trans le4), RC, ?_, ?_, O5, ?_, ?_, ?_, ?_⟩
  · exact sm_bind eS1 (sm_bind eS2 (sm_bind eS3 (sm_bind eS4 (by
      show (lazeCopy rs4.sofs l1 l2').map (·, rs4) = some (l, rs4)
      rw [eC]; rfl))))
  · exact I4.step (fun lb q hq => by
      rw [sofC'] at hq
      have := I4.lab lb q hq
      omega) (by omega) (Nat.le_refl _) I4.fresh
  · intro e he
    obtain ⟨⟨b, hb, eo⟩, hne⟩ := entsC e he
    have hbb : b.o < s4.g.bo := by
      rcases List.mem_append.1 hb with hb | hb
      · exact (fr1 b hb).1
      · have := (fr3 b hb).1
        omega
    refine ⟨by rw [eo]; omega, ?_⟩
    rcases hne with h | h
    · exact h
    · rcases List.mem_append.1 h with h | h
      · exact (fr1 e h).2
      · exact (fr3 e h).2
  · omega
  · omega
  · intro k hk
    rw [sofC', K4 k (List.mem_append_right _ hk)]
    exact K2 k (List.mem_append_right _ hk)
  · intro i hi
    rw [sf4 i (by omega), sof3, sf2 i (by omega), sof1]

/-! ## More steps: the final invariant of the shape side, simple goals, `+copy` -/

/-- The invariant of the laze that the shape walk returns: the totality track's `runShape_ret`. -/
theorem lazeOK_final {senv : ShapeEnv} {nm : Nomm} {sup : Option Nomm} (hs : Total.ShOK senv nm)
    (hsup : Total.SupOK senv sup) {gS : GoalS LS} {rs rs' : Comp.RSt LS} {l : Laze LS}
    (hgo : LazeOK rs.idg (simpleS gS)) (e : runShape senv sup nm gS rs = some (l, rs')) : LazeOK rs'.idg l :=
  (SR.got (runShape_ret senv nm sup hs hsup gS rs hgo) e).2.1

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
      Own st'.sofp (nex.laz.ents ++ K) ∧ s4.g.bo ≤ st'.g.bo ∧ st'.sofp = s4.sofp := by
  unfold copyLS at hrun
  obtain ⟨o, s5, e5, hrun⟩ := bind_some hrun
  obtain ⟨g5, eE, rfl⟩ := liftS_inv e5
  obtain ⟨laz, s6, e6, hrun⟩ := bind_some hrun
  have hrun' : some ((⟨laz, jmp0 o⟩ : NextL LS), s6) = some (nex, st') := hrun
  cases hrun'
  obtain ⟨_, hb5⟩ := emit_inv eE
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
  refine ⟨l, ?_, RC, ?_, ?_, O5, by omega, sofC'⟩
  · show (lazeCopy rs.sofs l1 l2).map (·, rs) = some (l, rs)
    rw [eC]; rfl
  · exact I4.step (fun lb q hq => by
      rw [sofC'] at hq
      have := I4.lab lb q hq
      omega) (by omega) (Nat.le_refl _) I4.fresh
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

/-! ## Two sub-runs from goals with no entry -/

set_option maxHeartbeats 1600000 in
/-- **Two sub-runs from goals with no entry** (a cell under `%pick`, `%5`, `%12`, `%2` without a bell): the run
of the second, `+past`, the run of the first, `+copy`. -/
theorem walk_bin {senv : ShapeEnv} {env : CallEnv} {y : Nomm}
    {r1S r2S : GoalS LS → SM LS (Laze LS)} {r1 r2 : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (h1 : WalkF r1S r1) (h2 : WalkF r2S r2)
    (hcy : hinted env.cod y = hinted senv.pure y) (hy : ∃ b, hinted senv.pure y = some b)
    {g1 g2 : Laze LS} {z1 z2 : Sure LS} {th2 : Jmp} {region : List Nat} {rs : Comp.RSt LS}
    {sB st' : GenSf TM} {ρ : Rens} {nex : NextL LS} {K : List (LazyEnt LS)}
    (R1 : ∀ sofs sofp ρ, RelB sofs sofp ρ g1 (Lazy.ofSure z1))
    (R2 : ∀ sofs sofp ρ, RelB sofs sofp ρ g2 (Lazy.ofSure z2))
    (ok1 : ∀ n, LazeOK n g1) (ok2 : ∀ n, LazeOK n g2) (hI : StI ρ rs sB)
    (hO : Own sB.sofp K) (hK : ∀ k ∈ K, k.o < sB.g.bo)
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
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) := by
  obtain ⟨nex2, s2, e2, hrun⟩ := bind_some hrun
  obtain ⟨nex2', s3, e3, hrun⟩ := bind_some hrun
  obtain ⟨g3, eP3, rfl⟩ := liftS_inv e3
  obtain ⟨nex1, s4, e4, hrun⟩ := bind_some hrun
  obtain ⟨l2, rs2, ρ2, eS2, le2, R2', I2, ok2', fr2, O2, bo2, id2, K2, sf2⟩ :=
    h2 (GoalS.next g2) (CGoalL.next (Lazy.ofSure z2) th2) region rs sB s2 ρ nex2 K
      (GoalR.next _ (R2 _ _ _)) (ok2 _) hI (fun e he => absurd he List.not_mem_nil) hO hK e2
  obtain ⟨l2', rs3, ρ3, pre3, eS3, le3, R3, I3, sof3, id3, bo3, ents3, hpre3⟩ :=
    past_step (senv := senv) I2 R2' hcy eP3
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
  obtain ⟨l1, rs4, ρ4, eS4, le4, R1', I4, ok1', fr1, O4, bo4, id4, K4, sf4⟩ :=
    h1 (GoalS.next g1) (CGoalL.next (Lazy.ofSure z1) nex2'.th) region rs3 ({ s2 with g := g3 } : GenSf TM) s4 ρ3
      nex1 (nex2'.laz.ents ++ K) (GoalR.next _ (R1 _ _ _)) (ok1 _) I3
      (fun e he => absurd he List.not_mem_nil) O3 (fun k hk => by
        show k.o < g3.bo
        rcases List.mem_append.1 hk with hk | hk
        · exact (fr3 k hk).1
        · have := hK k hk
          omega) e4
  have b4' : g3.bo ≤ s4.g.bo := bo4
  have R3' : RelB rs4.sofs s4.sofp ρ4 l2' nex2'.laz := R3.move le4
    (fun e he => sf4 e.o (ok3.ent e he).2.2) (fun e he => K4 e (List.mem_append_left _ he))
  obtain ⟨l, eC, RC, IC, frC, OC, boC, sofC⟩ := copy_step I4 R1' R3' ok1' (ok3.mono id4) fr1
    (fun e he => ⟨by have := (fr3 e he).1; omega, (fr3 e he).2⟩) O4 hrun
  refine ⟨l, rs4, ρ4, sm_bind eS2 (sm_bind eS3 (sm_bind eS4 eC)), le2.trans (le3.trans le4), RC, IC, frC, OC,
    by omega, by omega, ?_, ?_⟩
  · intro k hk
    rw [sofC, K4 k (List.mem_append_right _ hk)]
    exact K2 k hk
  · intro i hi
    rw [sf4 i (by omega), sof3, sf2 i hi]

/-! ## The case of a cell -/

set_option maxHeartbeats 1600000 in
/-- **A cell under `%next`**: `+split`, then the two halves. -/
theorem walk_consNext {senv : ShapeEnv} {env : CallEnv} {p q : Nomm}
    {rpS rqS : GoalS LS → SM LS (Laze LS)} {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)}
    (hp : WalkF rpS rp) (hq : WalkF rqS rq)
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
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i) := by
  obtain ⟨⟨hed, tel, o⟩, s1, e1, hrun⟩ := bind_some hrun
  unfold splitLS at e1
  obtain ⟨o', sA, eE, e1⟩ := bind_some e1
  obtain ⟨gA, eEm, rfl⟩ := liftS_inv eE
  obtain ⟨⟨h, t⟩, sB, eL, e1⟩ := bind_some e1
  have e1' : some ((h, t, o'), sB) = some ((hed, tel, o), s1) := e1
  cases e1'
  obtain ⟨_, hbA⟩ := emit_inv eEm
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
  have IB : StI ρ rs s1 := hI.step F.lab (by omega) (Nat.le_refl _) hI.fresh
  obtain ⟨l', rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN⟩ :=
    walk_node (x := q) (y := p) hp hq hcq hcp hhq hhp Rd Rr oka okb IB (fun e he => ⟨frS e he, neS e he⟩) OS
      (fun k hk => by have := hK k hk; omega) hrun
  refine ⟨l', rs', ρ', ?_, le, RN, IN, frN, ON, by omega, idN, fun k hk => by rw [KN k hk]; exact KS k hk, sfN⟩
  unfold consNext
  refine sm_bind (a := (ld, lr)) (st1 := rs) ?_ eN
  show (lazeSplit l).map (·, rs) = some ((ld, lr), rs)
  rw [eSp]; rfl

set_option maxHeartbeats 1600000 in
/-- **The case of a cell.** -/
theorem walk_cons {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm}
    (hc : env.cod = senv.pure) (hp : WalkAt senv env snd p) (hq : WalkAt senv env snd q) :
    WalkAt senv env snd (Nomm.cons p q) := by
  intro sup hs hsup gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hrun
  have hP := hp sup hs.1 hsup
  have hQ := hq sup hs.2 hsup
  have hcp : hinted env.cod p = hinted senv.pure p := by rw [hc]
  have hcq : hinted env.cod q = hinted senv.pure q := by rw [hc]
  have hhp := Total.ShOK.hinted hs.1
  have hhq := Total.ShOK.hinted hs.2
  have fin := fun {l : Laze LS} {rs' : Comp.RSt LS} (e : runShape senv sup (Nomm.cons p q) gS rs = some (l, rs')) =>
    lazeOK_final hs hsup hgo e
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
    obtain ⟨_, hbb⟩ := emit_inv eeb
    obtain ⟨l, rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN⟩ :=
      walk_bin (senv := senv) (y := p) (g1 := noneL) (g2 := noneL) (z1 := Sure.bunt) (z2 := Sure.bunt) hP hQ hcp hhp
        (fun _ _ _ => relB_bunt BlkE.nil) (fun _ _ _ => relB_bunt BlkE.nil) lazeOK_none lazeOK_none
        (hI.gen (g' := gb) (by omega)) hO (fun k hk => by
          have := hK k hk
          show k.o < gb.bo
          omega) hrun
    have eS : runShape senv sup (Nomm.cons p q) GoalS.pick rs = some (l, rs') := by
      rw [runShape]
      exact eN
    have boN' : gb.bo ≤ st'.g.bo := boN
    exact ⟨l, rs', ρ', eS, le, RN, IN, fin eS, frN, ON, by omega, idN, KN, sfN⟩
  | done =>
    obtain ⟨r, sa, ea, e0⟩ := bind_some e0
    obtain ⟨ga, era, rfl⟩ := liftS_inv ea
    obtain ⟨o, sb, eb, e0⟩ := bind_some e0
    obtain ⟨gb, eeb, rfl⟩ := liftS_inv eb
    have e0' : some ((CGoalL.next (Lazy.ofSure (lazyReg r)) (jmp0 o) : CGoalL LS),
        ({ ({ st with g := ga } : GenSf TM) with g := gb } : GenSf TM)) = some (goal', s0) := e0
    cases e0'
    dsimp only at hrun
    have b1 := re_inv era
    obtain ⟨_, b2'⟩ := emit_inv eeb
    have b2 : gb.bo = ga.bo + 1 := b2'
    clear b2'
    obtain ⟨l, rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN⟩ :=
      walk_consNext (senv := senv) (l := thisL) hP hQ hcp hcq hhp hhq
        (relB_sure rfl (fun _ => Iff.rfl) rfl) (lazeOK_this _)
        ((hI.gen (g' := ga) (by omega)).gen (g' := gb) (by show ga.bo ≤ gb.bo; omega))
        (fun e he => absurd he List.not_mem_nil) hO (fun k hk => by
          have := hK k hk
          show k.o < gb.bo
          omega) hrun
    have eS : runShape senv sup (Nomm.cons p q) GoalS.done rs = some (l, rs') := by
      rw [runShape]
      exact eN
    have boN' : gb.bo ≤ st'.g.bo := boN
    exact ⟨l, rs', ρ', eS, le, RN, IN, fin eS, frN, ON, by omega, idN, KN, sfN⟩
  | @next l laz th R =>
    have e0' : some ((CGoalL.next laz th : CGoalL LS), st) = some (goal', s0) := e0
    cases e0'
    dsimp only at hrun
    obtain ⟨l', rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN⟩ :=
      walk_consNext (senv := senv) hP hQ hcp hcq hhp hhq R hgo hI hfr hO hK hrun
    have eS : runShape senv sup (Nomm.cons p q) (GoalS.next l) rs = some (l', rs') := by
      rw [runShape]
      exact eN
    exact ⟨l', rs', ρ', eS, le, RN, IN, fin eS, frN, ON, boN, idN, KN, sfN⟩

/-! ## The cases `%0` and `%10` -/

/-- **The goal made simple** (`+simple-next`): a goal that is no need becomes the need of one fresh register. -/
theorem simple_step {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {gS : GoalS LS} {gL : CGoalL LS} {g g1 : Gen TM}
    {next : NextL LS} (hG : GoalR sofs sofp ρ gS gL) (h : simpleNextL gL g = some (next, g1)) :
    RelB sofs sofp ρ (simpleS gS) next.laz ∧ g.bo ≤ g1.bo ∧ next.laz.ents = gEnts gL := by
  cases hG with
  | pick z o =>
    unfold simpleNextL at h
    obtain ⟨r, ga, er, h⟩ := bindC_some h
    obtain ⟨o', gb, ee, h⟩ := bindC_some h
    have h' : some ((⟨Lazy.ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o'⟩ : NextL LS), gb) = some (next, g1) := h
    cases h'
    have b1 := re_inv er
    obtain ⟨_, b2⟩ := emit_inv ee
    exact ⟨relB_sure rfl (fun _ => Iff.rfl) rfl, by omega, rfl⟩
  | done =>
    unfold simpleNextL at h
    obtain ⟨r, ga, er, h⟩ := bindC_some h
    obtain ⟨o', gb, ee, h⟩ := bindC_some h
    have h' : some ((⟨Lazy.ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o'⟩ : NextL LS), gb) = some (next, g1) := h
    cases h'
    have b1 := re_inv er
    obtain ⟨_, b2⟩ := emit_inv ee
    exact ⟨relB_sure rfl (fun _ => Iff.rfl) rfl, by omega, rfl⟩
  | @next l z th R =>
    have h' : some ((⟨z, th⟩ : NextL LS), g) = some (next, g1) := h
    cases h'
    exact ⟨R, Nat.le_refl _, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **The case `%0`**: `+bomb` at axis 0, the goal made simple at axis 1, `+soft-from` and `+from` else. -/
theorem walk_n0 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (ax : Nat) :
    WalkAt senv env snd (Nomm.n0 ax) := by
  intro sup hs hsup gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hrun
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  by_cases h0 : ax = 0
  · rw [if_pos h0] at hrun
    obtain ⟨g1, eB, rfl⟩ := liftS_inv hrun
    unfold bombL at eB
    obtain ⟨o, gb, ee, eB⟩ := bindC_some eB
    have eB' : some ((⟨Lazy.ofSure Sure.bunt, jmp0 o⟩ : NextL LS), gb) = some (nex, g1) := eB
    cases eB'
    obtain ⟨_, hb⟩ := emit_inv ee
    refine ⟨noneL, rs, ρ, ?_, Rens.Le.refl ρ, relB_bunt BlkE.nil, hI.gen (by omega), lazeOK_none _,
      fun e he => absurd he List.not_mem_nil, hO.right, by show st.g.bo ≤ g1.bo; omega, Nat.le_refl _,
      fun _ _ => rfl, fun _ _ => rfl⟩
    rw [runShape, if_pos h0]
    rfl
  · rw [if_neg h0] at hrun
    obtain ⟨next, s1, e1, hrun⟩ := bind_some hrun
    obtain ⟨g1, eS, rfl⟩ := liftS_inv e1
    obtain ⟨R, b1, en⟩ := simple_step hG eS
    by_cases h1 : ax = 1
    · rw [if_pos h1] at hrun
      have hrun' : some (next, ({ st with g := g1 } : GenSf TM)) = some (nex, st') := hrun
      cases hrun'
      refine ⟨simpleS gS, rs, ρ, ?_, Rens.Le.refl ρ, R, hI.gen b1, hgo, fun x hx => ?_, by rw [en]; exact hO, b1,
        Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩
      · rw [runShape, if_neg h0, if_pos h1]
        rfl
      · rw [en] at hx
        have := (hfr x hx).1
        exact ⟨by show x.o < g1.bo; omega, (hfr x hx).2⟩
    · rw [if_neg h1] at hrun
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
        have eS : runShape senv sup (Nomm.n0 ax) gS rs = some (l', rs) := by
          rw [runShape, if_neg h0, if_neg h1]
          show (lazeFrom ax (simpleS gS)).map (·, rs) = _
          rw [eL]; rfl
        exact ⟨l', rs, ρ, eS, Rens.Le.refl ρ, RF, hI.step F.lab (by omega) (Nat.le_refl _) hI.fresh,
          lazeOK_final hs hsup hgo eS, fun x hx => ⟨frF x hx, neF x hx⟩, OF, by omega, Nat.le_refl _, KF,
          fun _ _ => rfl⟩

set_option maxHeartbeats 1600000 in
/-- **The case `%10`**: the goal made simple, `+into`, then the two halves. -/
theorem walk_n10 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {a : Nat} {v q : Nomm}
    (hc : env.cod = senv.pure) (hv : WalkAt senv env snd v) (hq : WalkAt senv env snd q) :
    WalkAt senv env snd (Nomm.n10 a v q) := by
  intro sup hs hsup gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hrun
  have hax : a ≠ 0 := hs.1
  have hV := hv sup hs.2.1 hsup
  have hQ := hq sup hs.2.2 hsup
  have hcv : hinted env.cod v = hinted senv.pure v := by rw [hc]
  have hcq : hinted env.cod q = hinted senv.pure q := by rw [hc]
  have hhv := Total.ShOK.hinted hs.2.1
  have hhq := Total.ShOK.hinted hs.2.2
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  obtain ⟨next, s1, e1, hrun⟩ := bind_some hrun
  obtain ⟨g1, eS, rfl⟩ := liftS_inv e1
  obtain ⟨R, b1, en⟩ := simple_step hG eS
  obtain ⟨⟨don, rec, o⟩, s2, e2, hrun⟩ := bind_some hrun
  unfold intoLS at e2
  obtain ⟨o', sA, eE, e2⟩ := bind_some e2
  obtain ⟨gA, eEm, rfl⟩ := liftS_inv eE
  obtain ⟨⟨d, r⟩, sB, eL, e2⟩ := bind_some e2
  have e2' : some ((d, r, o'), sB) = some ((don, rec, o), s2) := e2
  cases e2'
  obtain ⟨_, hbA'⟩ := emit_inv eEm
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
  have IB : StI ρ rs s2 := hI.step F.lab (by omega) (Nat.le_refl _) hI.fresh
  obtain ⟨l', rs', ρ', eN, le, RN, IN, frN, ON, boN, idN, KN, sfN⟩ :=
    walk_node (x := v) (y := q) hQ hV hcv hcq hhv hhq Rr Rd okb oka IB
      (fun e he => by
        rcases List.mem_append.1 he with h | h
        · exact ⟨frS e (List.mem_append_right _ h), neS e (List.mem_append_right _ h)⟩
        · exact ⟨frS e (List.mem_append_left _ h), neS e (List.mem_append_left _ h)⟩)
      (OS.sub (L' := (rec.ents ++ don.ents) ++ K) fun lb => by
        simp only [List.map_append, List.count_append]
        omega)
      (fun k hk => by have := hK k hk; omega) hrun
  have eSh : runShape senv sup (Nomm.n10 a v q) gS rs = some (l', rs') := by
    rw [runShape]
    refine sm_bind (a := (ld, lr)) (st1 := rs) ?_ eN
    show (lazeInto a (simpleS gS)).map (·, rs) = some ((ld, lr), rs)
    rw [eI]; rfl
  exact ⟨l', rs', ρ', eSh, le, RN, IN, lazeOK_final hs hsup hgo eSh, frN, ON, by omega, idN,
    fun k hk => by rw [KN k hk]; exact KS k hk, sfN⟩

/-! ## The case `%7` -/

/-- **`%7`**: the walk of the second formula, then the walk of the first toward what it handed back. -/
theorem walk_n7 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm}
    (hp : WalkAt senv env snd p) (hq : WalkAt senv env snd q) : WalkAt senv env snd (Nomm.n7 p q) := by
  intro sup hs hsup gS gL region rs st st' ρ nex K hG hgo hI hfr hO hK hrun
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  obtain ⟨nexq, s1, e1, e2⟩ := bind_some hrun
  obtain ⟨hsp, hsP, hsQ⟩ := hs
  have hsup' : Total.SupOK senv (some p) := fun s e => by cases e; exact hsp
  obtain ⟨l1, rs1, ρ1, r1, le1, R1, I1, ok1, fr1, O1, bo1, id1, K1, sf1⟩ :=
    hq (some p) hsQ hsup' gS gL region rs st s1 ρ nexq K hG hgo hI hfr hO hK e1
  obtain ⟨l2, rs2, ρ2, r2, le2, R2, I2, ok2, fr2, O2, bo2, id2, K2, sf2⟩ :=
    hp sup hsP hsup (GoalS.next l1) nexq.goal region rs1 s1 st' ρ1 nex K (GoalR.next nexq.th R1) ok1 I1 fr1 O1
      (fun k hk => Nat.lt_of_lt_of_le (hK k hk) bo1) e2
  refine ⟨l2, rs2, ρ2, ?_, le1.trans le2, R2, I2, ok2, fr2, O2, Nat.le_trans bo1 bo2, Nat.le_trans id1 id2,
    fun k hk => by rw [K2 k hk, K1 k hk], fun i hi => by rw [sf2 i (Nat.lt_of_lt_of_le hi id1), sf1 i hi]⟩
  rw [runShape]
  exact sm_bind r1 r2

/-! ## The top: `SimSum` from the law of the walk -/

/-- The two states at the start of a compile are under the invariant, with the empty renaming. -/
theorem stI_start : StI ⟨fun _ _ => False, fun _ _ => False, fun _ _ => False⟩ (rsSt0 : Comp.RSt LS)
    (GenSf.ofGen (gen0 : Gen TM)) := by
  refine ⟨fun l q hq => ?_, fun i _ => ?_, ⟨fun h => h.elim, fun h => h.elim⟩, ⟨fun h => h.elim, fun h => h.elim⟩,
    fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  · rw [show HoonMap.get (GenSf.ofGen (gen0 : Gen TM)).sofp l = Option.none from HoonMap.get_empty l] at hq
    cases hq
  · unfold sofsHas
    have h0 : ∀ x, x ∉ HoonSet.toList (rsSt0 : Comp.RSt LS).sofs := fun x => HoonSet.mem_empty x
    cases hc : (HoonSet.toList (rsSt0 : Comp.RSt LS).sofs).contains i with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.1 hc) (h0 i)

/-- **`SimSum T` from the law of the walk** at every nomm of the table, and (S-STATIC) of the nomms (the totality
track's premise under which the sweep compile returns). -/
theorem simSum_of_walk {T : Tab}
    (hsh : ∀ (scc : List Bell) (ml : Tbl NeedOrd) (c : Cache) (b : Bell) (nm : Nomm), T.inl b = some nm →
      StOK scc ml [] c → Total.ShOK (senvOf T scc ml [] c) nm)
    (hw : ∀ (scc : List Bell) (ml : Tbl NeedOrd) (c : Cache) (b : Bell) (nm : Nomm), T.inl b = some nm →
      StOK scc ml [] c → WalkAt (senvOf T scc ml [] c) (envOf T scc ml [] c) (sndOf T.code) nm) : SimSum T := by
  intro scc ml c b nm r st hinl hst hm
  have hs := hsh scc ml c b nm hinl hst
  cases hless : b.less with
  | void => rw [hless] at hm; cases hm
  | mk cape dat =>
    rw [hless] at hm
    obtain ⟨rsw, hsw, -⟩ := sweepRes_ret (senv := senvOf T scc ml [] c) (nm := nm) true
      (less := Sock.mk cape dat) (fun e => by cases e) hs
    refine ⟨rsw, hsw, ?_⟩
    unfold memberRes at hm
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hm
    obtain ⟨⟨nex, g1⟩, hrun, ⟨⟨nedF, laz, o⟩, g2⟩, hc, bak, hbak, sur', -, rfl, -⟩ := hm
    have hrun' : runLCS2 (envOf T scc ml [] c) (sndOf T.code) Option.none nm CGoalL.done []
        (GenSf.ofGen gen0) = some (nex, g1) := by
      unfold runModel at hrun
      simpa using hrun
    obtain ⟨l, rs', ρ', hshape, -, R, I, -⟩ := hw scc ml c b nm hinl hst Option.none hs (fun s e => by cases e)
      GoalS.done CGoalL.done [] rsSt0 (GenSf.ofGen gen0) g1 _ nex [] GoalR.done (lazeOK_this _) stI_start
      (fun x hx => by simp [gEnts] at hx) (fun lb p _ => by simp [gEnts]) (fun k hk => nomatch hk) hrun'
    have hlaz : laz = nex.laz := by
      unfold collapseShapeS at hc
      split at hc
      · cases hc
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hc
        obtain ⟨ord, -, ⟨nedF', g'⟩, -, ⟨-, rfl, -⟩, -⟩ := hc
        rfl
    have hl : rsw.l = l := by
      unfold sweepRes at hsw
      simp only [if_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsw
      obtain ⟨⟨l', st1⟩, hl', col, -, shape, -, sur, -, rfl⟩ := hsw
      rw [hshape] at hl'
      exact (Prod.mk.inj (Option.some.inj hl')).1.symm
    show WaySum rsw.l laz
    rw [hl, hlaz]
    exact relB_waySum I.mf1 R

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_node
open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_cons
open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_n0
open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_n10
open Formalization.SkaModel.RunSpec.Drv in
#print axioms walk_n7
open Formalization.SkaModel.RunSpec.Drv in
#print axioms simSum_of_walk
