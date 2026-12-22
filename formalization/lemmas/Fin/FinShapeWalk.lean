import lemmas.Fin.FinShapeDesc
import lemmas.Fin.FinShapeBake
import lemmas.Total.ShapeRun

/-!
# The walk: `+run-shape` against `+run`, the invariant and the law by cases (track FIN, run thirteen, task 3)

The step laws of the arms (`into_rel`, `split_rel`, `from_rel`, `copy_rel`, `past_rel`, `pastIf_rel`, `bound_rel`,
`sect_rel`, `fork_rel`, `lerf_rel_blocks`) relate one step of `+run-shape` to one step of `+run`.  This file states
what the two walks keep between the steps, and the law of the walk AT ONE NOMM in the form that composes:

* `Own`: a soft label is the label of at most one entry among the needs alive at once (counted, so that the
  order of the entries does not matter);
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

/-- **Ownership**: a soft label is the label of at most one entry of the list. -/
def Own (sofp : TM SoftPart) (L : List (LazyEnt LS)) : Prop :=
  ∀ lb p, HoonMap.get sofp lb = some p → (L.map (·.o)).count lb ≤ 1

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

/-- **The law of the walk at one nomm**, in the form that composes. -/
def WalkAt (senv : ShapeEnv) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  ∀ (sup : Option Nomm) (gS : GoalS LS) (gL : CGoalL LS) (region : List Nat) (rs : Comp.RSt LS)
    (st st' : GenSf TM) (ρ : Rens) (nex : NextL LS) (K : List (LazyEnt LS)),
    Total.ShOK senv nm → Total.SupOK senv sup → GoalR rs.sofs st.sofp ρ gS gL → LazeOK rs.idg (simpleS gS) → StI ρ rs st →
    (∀ x ∈ gEnts gL, x.o < st.g.bo ∧ sureEmpty x.sure = false) →
    Own st.sofp (gEnts gL ++ K) → (∀ k ∈ K, k.o < st.g.bo) →
    runLCS2 env snd sup nm gL region st = some (nex, st') →
    ∃ l rs' ρ', runShape senv sup nm gS rs = some (l, rs') ∧ ρ.Le ρ' ∧ RelB rs'.sofs st'.sofp ρ' l nex.laz ∧
      StI ρ' rs' st' ∧ LazeOK rs'.idg l ∧
      (∀ x ∈ nex.laz.ents, x.o < st'.g.bo ∧ sureEmpty x.sure = false) ∧
      Own st'.sofp (nex.laz.ents ++ K) ∧ st.g.bo ≤ st'.g.bo ∧ rs.idg ≤ rs'.idg ∧
      (∀ k ∈ K, HoonMap.get st'.sofp k.o = HoonMap.get st.sofp k.o) ∧
      (∀ i, i < rs.idg → sofsHas rs'.sofs i = sofsHas rs.sofs i)

/-! ## The case `%7` -/

/-- **`%7`**: the walk of the second formula, then the walk of the first toward what it handed back. -/
theorem walk_n7 {senv : ShapeEnv} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {p q : Nomm}
    (hp : WalkAt senv env snd p) (hq : WalkAt senv env snd q) : WalkAt senv env snd (Nomm.n7 p q) := by
  intro sup gS gL region rs st st' ρ nex K hs hsup hG hgo hI hfr hO hK hrun
  rw [runLCS2.eq_def] at hrun
  dsimp only at hrun
  obtain ⟨nexq, s1, e1, e2⟩ := bind_some hrun
  obtain ⟨hsp, hsP, hsQ⟩ := hs
  have hsup' : Total.SupOK senv (some p) := fun s e => by cases e; exact hsp
  obtain ⟨l1, rs1, ρ1, r1, le1, R1, I1, ok1, fr1, O1, bo1, id1, K1, sf1⟩ :=
    hq (some p) gS gL region rs st s1 ρ nexq K hsQ hsup' hG hgo hI hfr hO hK e1
  obtain ⟨l2, rs2, ρ2, r2, le2, R2, I2, ok2, fr2, O2, bo2, id2, K2, sf2⟩ :=
    hp sup (GoalS.next l1) nexq.goal region rs1 s1 st' ρ1 nex K hsP hsup (GoalR.next nexq.th R1) ok1 I1 fr1 O1
      (fun k hk => Nat.lt_of_lt_of_le (hK k hk) bo1) e2
  refine ⟨l2, rs2, ρ2, ?_, le1.trans le2, R2, I2, ok2, fr2, O2, Nat.le_trans bo1 bo2, Nat.le_trans id1 id2,
    fun k hk => by rw [K2 k hk, K1 k hk], fun i hi => by rw [sf2 i (Nat.lt_of_lt_of_le hi id1), sf1 i hi]⟩
  rw [runShape]
  show (runShape senv (some p) q gS >>= fun l => runShape senv sup p (GoalS.next l)) rs = some (l2, rs2)
  have h' : (runShape senv (some p) q gS >>= fun l => runShape senv sup p (GoalS.next l)) rs =
      (runShape senv (some p) q gS rs).bind (fun x => runShape senv sup p (GoalS.next x.1) x.2) := rfl
  rw [h', r1]
  exact r2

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
    obtain ⟨l, rs', ρ', hshape, -, R, I, -⟩ := hw scc ml c b nm hinl hst Option.none GoalS.done CGoalL.done []
      rsSt0 (GenSf.ofGen gen0) g1 _ nex [] hs (fun s e => by cases e) GoalR.done (lazeOK_this _) stI_start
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
#print axioms walk_n7
open Formalization.SkaModel.RunSpec.Drv in
#print axioms simSum_of_walk
