import lemmas.Bwd.BwdShapeLaw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (SHAPE-SURE-T), proved: `runShape_sureT` (track BWD, run two, 2026-12-22)

The induction over the nomm that puts the total node laws of `BwdShapeLaw.lean` together along the text of
`runShape`.  It is track FIN's `runShape_sp` (`lemmas/Fin/FinShapeRun.lean`) with `SureLawT` in the place of
`SureLaw` and each node law replaced by its total twin: the text of the induction is FIN's, taken by the script
`B/r2/pa/shapeT.py` (rerun it when FIN's file changes); `SP` and the laws of the steps on needs (`sp_copy`,
`sp_past`, `sp_sect`, `sp_sixBranch`, `sp_sixShape`) are FIN's as they are. -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

set_option linter.unusedSectionVars false

variable {S : Type} [HoonSet S]

theorem sp_consNextT {env : ShapeEnv} (H : ShEnvT (gul := gul) env) {sup : Option Nomm} {p q : Nomm}
    {rp rq : GoalS S → SM S (Laze S)} {laz : Laze S}
    (hp : ∀ g, SP (rp g) (fun l => SureLawT (gul := gul) env.cod sup p (GoalLacks g) l.sure))
    (hq : ∀ g, SP (rq g) (fun l => SureLawT (gul := gul) env.cod sup q (GoalLacks g) l.sure)) :
    SP (consNext env rp rq p q laz)
      (fun l => SureLawT (gul := gul) env.cod sup (Nomm.cons p q) (fun v => ¬ HasS laz.sure v) l.sure) := by
  unfold consNext
  refine SP.bind (Q := fun ht => lazeSplit laz = some ht) (SP.lift fun a e => e) fun ht hsp => ?_
  obtain ⟨hed, tel⟩ := ht
  dsimp only
  refine SP.bind (sp_past env hed q) fun hed' hph => ?_
  refine SP.bind (hq (GoalS.next tel)) fun l2 h2 => ?_
  refine SP.bind (sp_past env l2 p) fun l2' hp2 => ?_
  refine SP.bind (hp (GoalS.next hed')) fun l1 h1 => ?_
  exact (sp_copy l1 l2').mono fun l hl => consNext_lawT (gul := gul) H hsp hph h2 hp2 h1 hl

/-! ## 3. The law -/

/-- **(SHAPE-SURE-T)**: the sure need of every return of `+run-shape` is right in the total form, at every
nomm, `sup` and goal. -/
theorem runShape_spT {env : ShapeEnv} (H : ShEnvT (gul := (A 0)) env) : ∀ (nm : Nomm) (sup : Option Nomm) (goal : GoalS S),
    SP (runShape env sup nm goal) (fun l => SureLawT (gul := (A 0)) env.cod sup nm (GoalLacks goal) l.sure) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup goal
    cases goal with
    | pick =>
      rw [runShape]
      refine SP.bind (ihq sup (GoalS.next noneL)) fun l2 h2 => ?_
      refine SP.bind (sp_past env l2 p) fun l2' hp2 => ?_
      refine SP.bind (ihp sup (GoalS.next noneL)) fun l1 h1 => ?_
      exact (sp_copy l1 l2').mono fun l hl =>
        cons_pick_lawT (gul := A 0) H hl hp2 (h1.mono fun v h => lacks_none h) (h2.mono fun v h => lacks_none h)
    | done =>
      rw [runShape]
      exact (sp_consNextT (gul := A 0) H (ihp sup) (ihq sup)).mono fun l h => h.mono fun v hv => hv (hasS_simple_this v)
    | next laz =>
      rw [runShape]
      exact sp_consNextT (gul := A 0) H (ihp sup) (ihq sup)
  | n0 ax =>
    intro sup goal
    rw [runShape]
    refine SP.ite (fun _ => SP.pure (sureLawT_bunt rfl)) (fun h0 => ?_)
    refine SP.ite (fun h1 => SP.pure ?_) (fun h1 => SP.lift fun l hl => ?_)
    · subst h1
      exact zero_one_lawT.mono fun v hv => lacks_simple hv
    · exact (zero_lawT (gul := A 0) hl).mono fun v hv => lacks_simple hv
  | n1 k =>
    intro sup goal
    rw [runShape]
    exact SP.pure (sureLawT_bunt rfl)
  | n2 p q info ihp ihq =>
    intro sup goal
    cases info with
    | none =>
      rw [runShape]
      refine SP.bind (ihq sup (GoalS.next thisL)) fun lf h2 => ?_
      refine SP.bind (sp_past env lf p) fun lf' hp2 => ?_
      refine SP.bind (ihp sup (GoalS.next thisL)) fun ls h1 => ?_
      exact (sp_copy ls lf').mono fun l hl =>
        two_lawT (gul := A 0) H hl hp2 (h1.mono fun v h => lacks_this h) (h2.mono fun v h => lacks_this h)
    | some bk =>
      obtain ⟨b, k⟩ := bk
      rw [runShape.eq_def]
      dsimp only
      refine SP.bind (SP.triv _) fun pu _ => ?_
      refine SP.bind (Q := fun lf0 : Laze S => SureLawT (gul := (A 0)) env.cod sup q (fun _ => False) lf0.sure) ?_
        fun lf0 h0 => ?_
      · refine SP.ite (fun _ => SP.pure (sureLawT_bunt rfl)) (fun _ => ?_)
        exact (ihq sup (GoalS.next noneL)).mono fun l h => h.mono fun v hv => lacks_none hv
      refine SP.bind (sp_past env lf0 p) fun lf hpf => ?_
      refine SP.bind (Q := fun ls : Laze S => SureLawT (gul := (A 0)) env.cod sup p (fun v => ∃ ned, ¬ hasO ned v ∧
        ordNoLax ned = true ∧
        softTest env p q b k ned (if env.jet b then NeedOrd.none else env.sure b) sup = some false) ls.sure) ?_
        fun ls hls => ?_
      · refine SP.ite (fun _ => ?_) (fun _ => ?_)
        · exact (ihp sup (GoalS.next noneL)).mono fun l h => h.mono fun v hv => (lacks_none hv).elim
        · refine SP.bind (Q := fun ned => ordNoLax ned = true) ?_ fun ned hned => ?_
          · cases k with
            | none => exact SP.lift fun nd e => H.nolax b nd e
            | some kn =>
              cases kn with
              | atom a => exact SP.lift fun nd e => H.nolax b nd e
              | cell y z => exact SP.pure rfl
          · refine SP.bind (Q := fun soft => softTest env p q b k ned
              (if env.jet b then NeedOrd.none else env.sure b) sup = some soft) (SP.lift fun a e => e)
              fun soft hsoft => ?_
            refine SP.ite (fun hns => ?_) (fun _ => ?_)
            · have e : soft = false := by simpa using hns
              subst e
              exact (ihp sup (GoalS.next (nedL ned))).mono fun l h => h.mono fun v hv =>
                ⟨ned, fun ho => hv (hasS_ned ho), hned, hsoft⟩
            · refine SP.bind (SP.triv _) fun i _ => SP.bind (SP.triv _) fun _ _ =>
                SP.bind (SP.triv _) fun e _ => ?_
              exact (ihp sup (GoalS.next ⟨SureO.bunt, [e]⟩)).mono fun l h => h.mono fun v hv =>
                (hv (hasS_bunt v)).elim
      exact (sp_copy ls lf).mono fun l hl => call_lawT (gul := A 0) H h0 hpf hls hl
  | n3 p ih =>
    intro sup goal
    have hthis := (ih sup (GoalS.next thisL)).mono fun (l' : Laze S) h =>
      three_lawT (gul := A 0) (lack := GoalLacks goal) (h.mono fun v hv => lacks_this hv)
    cases goal with
    | next l =>
      rw [runShape]
      refine SP.ite (fun hn => ?_) (fun _ => hthis)
      exact (ih sup (GoalS.next l)).mono fun l' h => three_lawT (gul := A 0) (h.mono fun v hv =>
        hv (hasS_empty (by simp only [noneEq, Bool.and_eq_true] at hn; exact hn.1) v))
    | done =>
      rw [runShape]
      · exact hthis
      · intro l e; cases e
    | pick =>
      rw [runShape]
      · exact hthis
      · intro l e; cases e
  | n4 p ih =>
    intro sup goal
    rw [runShape]
    exact (ih sup (GoalS.next thisL)).mono fun l' h => four_lawT (gul := A 0) (h.mono fun v hv => lacks_this hv)
  | n5 p q ihp ihq =>
    intro sup goal
    rw [runShape]
    refine SP.bind (ihq sup (GoalS.next thisL)) fun lq h2 => ?_
    refine SP.bind (sp_past env lq p) fun lq' hp2 => ?_
    refine SP.bind (ihp sup (GoalS.next thisL)) fun lp h1 => ?_
    exact (sp_copy lp lq').mono fun l hl =>
      five_lawT (gul := A 0) H hl hp2 (h1.mono fun v h => lacks_this h) (h2.mono fun v h => lacks_this h)
  | n6 p q r ihp ihq ihr =>
    intro sup goal
    have hp := ihp sup (GoalS.pick : GoalS S)
    cases goal with
    | next laz =>
      rw [runShape]
      exact (sp_sixShape hp).mono fun l ⟨lc, lz, hc, hz, hl⟩ => six_lawT (gul := A 0) (hc.mono fun v hv => hv) hl hz
    | done =>
      rw [runShape]
      · exact (sp_sixBranch hp).mono fun l ⟨lc, lz, hc, hz, hl⟩ => six_lawT (gul := A 0) (hc.mono fun v hv => hv) hl hz
      · intro l e; cases e
    | pick =>
      rw [runShape]
      · exact (sp_sixBranch hp).mono fun l ⟨lc, lz, hc, hz, hl⟩ => six_lawT (gul := A 0) (hc.mono fun v hv => hv) hl hz
      · intro l e; cases e
  | n7 p q ihp ihq =>
    intro sup goal
    rw [runShape]
    refine SP.bind (ihq (some p) goal) fun lq hq => ?_
    exact (ihp sup (GoalS.next lq)).mono fun l hp => seven_lawT (gul := A 0) H.hc hq hp
  | n10 a v q ihv ihq =>
    intro sup goal
    rw [runShape]
    refine SP.bind (Q := fun dr => lazeInto a (simpleS goal) = some dr) (SP.lift fun x e => e) fun dr hin => ?_
    obtain ⟨don, rec⟩ := dr
    dsimp only
    refine SP.bind (sp_past env rec v) fun rec' hpr => ?_
    refine SP.bind (ihv sup (GoalS.next don)) fun lDon hd => ?_
    refine SP.bind (sp_past env lDon q) fun lDon' hpd => ?_
    refine SP.bind (ihq sup (GoalS.next rec')) fun lRec hrc => ?_
    exact (sp_copy lRec lDon').mono fun l hl =>
      (ten_lawT (gul := A 0) H hin hpr hd hpd hrc hl).mono fun u hu => lacks_simple hu
  | n11s tag q body ih =>
    intro sup goal
    rw [runShape]
    refine SP.ite (fun _ => (ih sup goal).mono fun l h => hintS_lawT (gul := A 0) h) (fun _ => ?_)
    exact SP.bind (SP.triv _) fun gol _ => SP.bind (SP.triv _) fun lf _ => SP.bind (SP.triv _) fun i _ =>
      SP.pure (sureLawT_bunt rfl)
  | n11d tag h q body ihh ihq =>
    intro sup goal
    rw [runShape]
    refine SP.ite (fun hd => ?_) (fun _ => ?_)
    · have hd' : hintDynamic tag = false := by simpa using hd
      refine SP.bind (ihq sup goal) fun lf hq => ?_
      refine SP.ite (fun hsafe => SP.pure (hintD_safe_lawT hd' hsafe hq)) (fun _ => ?_)
      refine SP.bind (sp_past env lf h) fun lf' hp => ?_
      refine SP.bind (ihh sup (GoalS.next noneL)) fun lt ht => ?_
      exact (sp_copy lt lf').mono fun l hl => hintD_lawT (gul := A 0) H hd' hq hp (ht.mono fun v hv => lacks_none hv) hl
    · refine SP.bind (SP.triv _) fun gol _ => SP.bind (SP.triv _) fun lf _ => SP.bind (SP.triv _) fun i _ => ?_
      refine SP.bind (ihh sup (GoalS.next thisL)) fun lt ht => ?_
      exact (sp_copy lt (lazeBound i lf)).mono fun l hl =>
        hintDyn_lawT (gul := A 0) (ht.mono fun v hv => lacks_this hv) hl rfl
  | n12 p q ihp ihq =>
    intro sup goal
    rw [runShape]
    refine SP.bind (ihq sup (GoalS.next thisL)) fun lq h2 => ?_
    refine SP.bind (sp_past env lq p) fun lq' hp2 => ?_
    refine SP.bind (ihp sup (GoalS.next thisL)) fun lp h1 => ?_
    exact (sp_copy lp lq').mono fun l hl =>
      twelve_lawT (gul := A 0) H hl hp2 (h1.mono fun v h => lacks_this h) (h2.mono fun v h => lacks_this h)
  | mean p b q body k ihp ihq =>
    intro sup goal
    rw [runShape]
    refine SP.bind (SP.triv _) fun gol _ => SP.bind (SP.triv _) fun lf _ => SP.bind (SP.triv _) fun i _ => ?_
    refine SP.bind (SP.triv _) fun kon _ => ?_
    refine SP.bind (Q := fun ned => ordNoLax ned = true) ?_ fun ned hned => ?_
    · exact SP.ite (fun _ => SP.pure rfl) (fun _ => SP.lift fun nd e => H.nolax b nd e)
    refine SP.bind (Q := fun snd => soundS env p ned = some snd) (SP.lift fun a e => e) fun snd hsnd => ?_
    refine SP.bind (Q := fun la : Laze S => la.sure = SureO.bunt ∨ ∃ ned, la.sure = ⟨ned, HoonSet.empty⟩ ∧
      soundFar env.cod 3 p ned = some true ∧ ordNoLax ned = true) ?_ fun la hla => ?_
    · refine SP.ite (fun hs => SP.pure (Or.inr ⟨ned, rfl, by subst hs; exact hsnd, hned⟩)) (fun _ => ?_)
      exact SP.bind (SP.triv _) fun j _ => SP.bind (SP.triv _) fun _ _ => SP.bind (SP.triv _) fun e _ =>
        SP.pure (Or.inl rfl)
    refine SP.bind (ihp sup (GoalS.next la)) fun lt ht => ?_
    exact (sp_copy lt (lazeBound i lf)).mono fun l hl => mean_lawT (gul := A 0) hla ht hl rfl

/-- **(SHAPE-SURE-T)**, written out: a return of `+run-shape`, a subject of the annotation that does not have
what the sure need of the result asks: the run of the nomm ENDS (eventually in the fuel) in the crash with the
trace it was entered with, or in a product that does not have what the sure need of the goal asks. -/
theorem runShape_sureT {env : ShapeEnv} (H : ShEnvT (gul := (A 0)) env) {nm : Nomm} {sup : Option Nomm} {goal : GoalS S}
    {st st' : Comp.RSt S} {l : Laze S} (h : runShape env sup nm goal st = some (l, st')) {x : Noun}
    (ha : Ann env.cod nm x) (hs : SupAt (gul := (A 0)) env.cod sup x) (hx : ¬ HasS l.sure x) (t : Trace) :
    ∃ r, SkaModel.Ev (fun m => nommF libT (A 0) env.cod m t x nm) r ∧
      (r = Tone.two t ∨ ∃ v, r = Tone.zero v ∧ GoalLacks goal v) :=
  runShape_spT H nm sup goal st l st' h x ha hs hx t

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms runShape_sureT
