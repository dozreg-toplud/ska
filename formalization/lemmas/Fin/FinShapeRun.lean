import lemmas.Fin.FinShapeLaw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # L1, (SHAPE-SURE), proved: `runShape_sure` (track FIN, run ten, 2026-12-21)

The induction over the nomm that puts the node laws of `FinShapeLaw.lean` together along the text of
`runShape` (`lemmas/Run/Model/Ska/RunShape.lean`).  `SP m Q`: every return of the step `m`, from any state,
satisfies `Q` (the law does not read the state: `id-gen` and `sofs` move entries, never the sure need). -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

set_option linter.unusedSectionVars false

variable {S : Type} [HoonSet S]

/-! ## 1. Returns of a step -/

/-- Every return of the step satisfies `Q`. -/
def SP {α : Type} (m : SM S α) (Q : α → Prop) : Prop := ∀ st a st', m st = some (a, st') → Q a

theorem SP.pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : SP (Pure.pure a : SM S α) Q := by
  intro st a' st' e
  have e' : some (a, st) = some (a', st') := e
  cases e'
  exact h

theorem SP.bind {α β : Type} {m : SM S α} {f : α → SM S β} {Q : α → Prop} {R : β → Prop} (h : SP m Q)
    (hf : ∀ a, Q a → SP (f a) R) : SP (m >>= f) R := by
  intro st b st' e
  have h' : (m >>= f) st = (m st).bind (fun p => f p.1 p.2) := rfl
  rw [h'] at e
  cases hm : m st with
  | none => rw [hm] at e; cases e
  | some p =>
    rw [hm] at e
    exact hf p.1 (h st p.1 p.2 hm) p.2 b st' e

theorem SP.mono {α : Type} {m : SM S α} {Q R : α → Prop} (h : SP m Q) (hq : ∀ a, Q a → R a) : SP m R :=
  fun st a st' e => hq a (h st a st' e)

theorem SP.triv {α : Type} (m : SM S α) : SP m (fun _ => True) := fun _ _ _ _ => trivial

theorem SP.lift {α : Type} {o : Option α} {Q : α → Prop} (h : ∀ a, o = some a → Q a) :
    SP (shLiftS o : SM S α) Q := by
  intro st a st' e
  cases o with
  | none => cases e
  | some v =>
    have e' : some (v, st) = some (a, st') := e
    cases e'
    exact h _ rfl

theorem SP.ite {α : Type} {c : Prop} [Decidable c] {a b : SM S α} {Q : α → Prop} (ha : c → SP a Q)
    (hb : ¬ c → SP b Q) : SP (if c then a else b) Q := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

/-! ## 2. The arms -/

theorem sp_copy (l1 l2 : Laze S) : SP (lazeCopyM l1 l2) (fun l => Copy l1 l2 l) := by
  intro st l st' e
  have e' : (lazeCopy st.sofs l1 l2).map (·, st) = some (l, st') := e
  obtain ⟨l', hl, e2⟩ := Option.map_eq_some_iff.1 e'
  cases e2
  unfold lazeCopy at hl
  dsimp only at hl
  split at hl
  · cases hl; rfl
  · split at hl
    · cases hl; rfl
    · obtain ⟨merged, -, e3⟩ := Option.map_eq_some_iff.1 hl
      cases e3; rfl

theorem sp_past (env : ShapeEnv) (laz : Laze S) (nom : Nomm) :
    SP (lazePast env laz nom) (fun l => Past env nom laz l) := by
  unfold lazePast
  refine SP.ite (fun h => SP.pure (Or.inr ⟨rfl, Or.inl h⟩)) (fun _ => ?_)
  refine SP.bind (Q := fun h => hinted env.pure nom = some h) (SP.lift fun a e => e) fun h hh => ?_
  refine SP.ite (fun hc => SP.pure (Or.inr ⟨rfl, Or.inr (by cases h <;> simp_all)⟩)) (fun _ => ?_)
  exact SP.bind (SP.triv _) fun i _ => SP.pure (Or.inl rfl)

theorem sp_sect (l0 l1 : Laze S) : SP (lazeSect l0 l1) (fun l => l.sure = SureO.bunt) := by
  unfold lazeSect
  exact SP.bind (SP.triv _) fun o0 _ => SP.bind (SP.triv _) fun o1 _ => SP.pure rfl

theorem sp_sixBranch {rp rq rr : GoalS S → SM S (Laze S)} {gb : GoalS S} {Q : Laze S → Prop}
    (hp : SP (rp GoalS.pick) Q) :
    SP (sixBranch rp rq rr gb) (fun l => ∃ lc lz : Laze S, Q lc ∧ lz.sure = SureO.bunt ∧ Copy lc lz l) := by
  unfold sixBranch
  exact SP.bind (SP.triv _) fun l1 _ => SP.bind (SP.triv _) fun l0 _ => SP.bind (sp_sect l0 l1) fun lz hz =>
    SP.bind hp fun lc hc => (sp_copy lc lz).mono fun l hl => ⟨lc, lz, hc, hz, hl⟩

theorem sp_sixShape {rp rq rr : GoalS S → SM S (Laze S)} {q r : Nomm} {laz : Laze S} {Q : Laze S → Prop}
    (hp : SP (rp GoalS.pick) Q) :
    SP (sixShape rp rq rr q r laz) (fun l => ∃ lc lz : Laze S, Q lc ∧ lz.sure = SureO.bunt ∧ Copy lc lz l) := by
  unfold sixShape
  refine SP.ite (fun _ => ?_) (fun _ => sp_sixBranch hp)
  refine SP.bind (SP.triv _) fun st _ => SP.bind (SP.triv _) fun ler _ => ?_
  cases ler with
  | none => exact sp_sixBranch hp
  | some l => exact sp_sixBranch hp

theorem sp_consNext {env : ShapeEnv} (H : ShEnv (gul := gul) env) {sup : Option Nomm} {p q : Nomm}
    {rp rq : GoalS S → SM S (Laze S)} {laz : Laze S}
    (hp : ∀ g, SP (rp g) (fun l => SureLaw (gul := gul) env.cod sup p (GoalLacks g) l.sure))
    (hq : ∀ g, SP (rq g) (fun l => SureLaw (gul := gul) env.cod sup q (GoalLacks g) l.sure)) :
    SP (consNext env rp rq p q laz)
      (fun l => SureLaw (gul := gul) env.cod sup (Nomm.cons p q) (fun v => ¬ HasS laz.sure v) l.sure) := by
  unfold consNext
  refine SP.bind (Q := fun ht => lazeSplit laz = some ht) (SP.lift fun a e => e) fun ht hsp => ?_
  obtain ⟨hed, tel⟩ := ht
  dsimp only
  refine SP.bind (sp_past env hed q) fun hed' hph => ?_
  refine SP.bind (hq (GoalS.next tel)) fun l2 h2 => ?_
  refine SP.bind (sp_past env l2 p) fun l2' hp2 => ?_
  refine SP.bind (hp (GoalS.next hed')) fun l1 h1 => ?_
  exact (sp_copy l1 l2').mono fun l hl => consNext_law (gul := gul) H hsp hph h2 hp2 h1 hl

/-! ## 3. The law -/

/-- **L1, (SHAPE-SURE)**: the sure need of every return of `+run-shape` is right, at every nomm, `sup` and
goal. -/
theorem runShape_sp {env : ShapeEnv} (H : ShEnv (gul := gul) env) : ∀ (nm : Nomm) (sup : Option Nomm) (goal : GoalS S),
    SP (runShape env sup nm goal) (fun l => SureLaw (gul := gul) env.cod sup nm (GoalLacks goal) l.sure) := by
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
        cons_pick_law (gul := gul) H hl hp2 (h1.mono fun v h => lacks_none h) (h2.mono fun v h => lacks_none h)
    | done =>
      rw [runShape]
      exact (sp_consNext (gul := gul) H (ihp sup) (ihq sup)).mono fun l h => h.mono fun v hv => hv (hasS_simple_this v)
    | next laz =>
      rw [runShape]
      exact sp_consNext (gul := gul) H (ihp sup) (ihq sup)
  | n0 ax =>
    intro sup goal
    rw [runShape]
    refine SP.ite (fun _ => SP.pure (sureLaw_bunt rfl)) (fun h0 => ?_)
    refine SP.ite (fun h1 => SP.pure ?_) (fun h1 => SP.lift fun l hl => ?_)
    · subst h1
      exact zero_one_law.mono fun v hv => lacks_simple hv
    · exact (zero_law (gul := gul) hl).mono fun v hv => lacks_simple hv
  | n1 k =>
    intro sup goal
    rw [runShape]
    exact SP.pure (sureLaw_bunt rfl)
  | n2 p q info ihp ihq =>
    intro sup goal
    cases info with
    | none =>
      rw [runShape]
      refine SP.bind (ihq sup (GoalS.next thisL)) fun lf h2 => ?_
      refine SP.bind (sp_past env lf p) fun lf' hp2 => ?_
      refine SP.bind (ihp sup (GoalS.next thisL)) fun ls h1 => ?_
      exact (sp_copy ls lf').mono fun l hl =>
        two_law (gul := gul) H hl hp2 (h1.mono fun v h => lacks_this h) (h2.mono fun v h => lacks_this h)
    | some bk =>
      obtain ⟨b, k⟩ := bk
      rw [runShape.eq_def]
      dsimp only
      refine SP.bind (SP.triv _) fun pu _ => ?_
      refine SP.bind (Q := fun lf0 : Laze S => SureLaw (gul := gul) env.cod sup q (fun _ => False) lf0.sure) ?_
        fun lf0 h0 => ?_
      · refine SP.ite (fun _ => SP.pure (sureLaw_bunt rfl)) (fun _ => ?_)
        exact (ihq sup (GoalS.next noneL)).mono fun l h => h.mono fun v hv => lacks_none hv
      refine SP.bind (sp_past env lf0 p) fun lf hpf => ?_
      refine SP.bind (Q := fun ls : Laze S => SureLaw (gul := gul) env.cod sup p (fun v => ∃ ned, ¬ hasO ned v ∧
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
      exact (sp_copy ls lf).mono fun l hl => call_law (gul := gul) H h0 hpf hls hl
  | n3 p ih =>
    intro sup goal
    have hthis := (ih sup (GoalS.next thisL)).mono fun (l' : Laze S) h =>
      three_law (gul := gul) (lack := GoalLacks goal) (h.mono fun v hv => lacks_this hv)
    cases goal with
    | next l =>
      rw [runShape]
      refine SP.ite (fun hn => ?_) (fun _ => hthis)
      exact (ih sup (GoalS.next l)).mono fun l' h => three_law (gul := gul) (h.mono fun v hv =>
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
    exact (ih sup (GoalS.next thisL)).mono fun l' h => four_law (gul := gul) (h.mono fun v hv => lacks_this hv)
  | n5 p q ihp ihq =>
    intro sup goal
    rw [runShape]
    refine SP.bind (ihq sup (GoalS.next thisL)) fun lq h2 => ?_
    refine SP.bind (sp_past env lq p) fun lq' hp2 => ?_
    refine SP.bind (ihp sup (GoalS.next thisL)) fun lp h1 => ?_
    exact (sp_copy lp lq').mono fun l hl =>
      five_law (gul := gul) H hl hp2 (h1.mono fun v h => lacks_this h) (h2.mono fun v h => lacks_this h)
  | n6 p q r ihp ihq ihr =>
    intro sup goal
    have hp := ihp sup (GoalS.pick : GoalS S)
    cases goal with
    | next laz =>
      rw [runShape]
      exact (sp_sixShape hp).mono fun l ⟨lc, lz, hc, hz, hl⟩ => six_law (gul := gul) (hc.mono fun v hv => hv) hl hz
    | done =>
      rw [runShape]
      · exact (sp_sixBranch hp).mono fun l ⟨lc, lz, hc, hz, hl⟩ => six_law (gul := gul) (hc.mono fun v hv => hv) hl hz
      · intro l e; cases e
    | pick =>
      rw [runShape]
      · exact (sp_sixBranch hp).mono fun l ⟨lc, lz, hc, hz, hl⟩ => six_law (gul := gul) (hc.mono fun v hv => hv) hl hz
      · intro l e; cases e
  | n7 p q ihp ihq =>
    intro sup goal
    rw [runShape]
    refine SP.bind (ihq (some p) goal) fun lq hq => ?_
    exact (ihp sup (GoalS.next lq)).mono fun l hp => seven_law (gul := gul) H.hc hq hp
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
      (ten_law (gul := gul) H hin hpr hd hpd hrc hl).mono fun u hu => lacks_simple hu
  | n11s tag q body ih =>
    intro sup goal
    rw [runShape]
    refine SP.ite (fun _ => (ih sup goal).mono fun l h => hintS_law (gul := gul) h) (fun _ => ?_)
    exact SP.bind (SP.triv _) fun gol _ => SP.bind (SP.triv _) fun lf _ => SP.bind (SP.triv _) fun i _ =>
      SP.pure (sureLaw_bunt rfl)
  | n11d tag h q body ihh ihq =>
    intro sup goal
    rw [runShape]
    refine SP.ite (fun hd => ?_) (fun _ => ?_)
    · have hd' : hintDynamic tag = false := by simpa using hd
      refine SP.bind (ihq sup goal) fun lf hq => ?_
      refine SP.ite (fun hsafe => SP.pure (hintD_safe_law hd' hsafe hq)) (fun _ => ?_)
      refine SP.bind (sp_past env lf h) fun lf' hp => ?_
      refine SP.bind (ihh sup (GoalS.next noneL)) fun lt ht => ?_
      exact (sp_copy lt lf').mono fun l hl => hintD_law (gul := gul) H hd' hq hp (ht.mono fun v hv => lacks_none hv) hl
    · refine SP.bind (SP.triv _) fun gol _ => SP.bind (SP.triv _) fun lf _ => SP.bind (SP.triv _) fun i _ => ?_
      refine SP.bind (ihh sup (GoalS.next thisL)) fun lt ht => ?_
      exact (sp_copy lt (lazeBound i lf)).mono fun l hl =>
        hintDyn_law (gul := gul) (ht.mono fun v hv => lacks_this hv) hl rfl
  | n12 p q ihp ihq =>
    intro sup goal
    rw [runShape]
    refine SP.bind (ihq sup (GoalS.next thisL)) fun lq h2 => ?_
    refine SP.bind (sp_past env lq p) fun lq' hp2 => ?_
    refine SP.bind (ihp sup (GoalS.next thisL)) fun lp h1 => ?_
    exact (sp_copy lp lq').mono fun l hl =>
      twelve_law (gul := gul) H hl hp2 (h1.mono fun v h => lacks_this h) (h2.mono fun v h => lacks_this h)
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
    exact (sp_copy lt (lazeBound i lf)).mono fun l hl => mean_law (gul := gul) hla ht hl rfl

/-- **L1, (SHAPE-SURE)**, written out: a return of `+run-shape`, a subject of the annotation that does not have
what the sure need of the result asks: the nomm, whenever its run ends, crashes with the trace it was entered
with, or returns a product that does not have what the sure need of the goal asks. -/
theorem runShape_sure {env : ShapeEnv} (H : ShEnv (gul := gul) env) {nm : Nomm} {sup : Option Nomm} {goal : GoalS S}
    {st st' : Comp.RSt S} {l : Laze S} (h : runShape env sup nm goal st = some (l, st')) {x : Noun}
    (ha : Ann env.cod nm x) (hs : SupAt (gul := gul) env.cod sup x) (hx : ¬ HasS l.sure x) {m : Nat} {t : Trace} {r : Tone}
    (hr : nommF libT gul env.cod m t x nm = some r) :
    r = Tone.two t ∨ ∃ v, r = Tone.zero v ∧ GoalLacks goal v :=
  runShape_sp (gul := gul) H nm sup goal st l st' h x ha hs hx t m r hr

end Drv
end Formalization.SkaModel.RunSpec
