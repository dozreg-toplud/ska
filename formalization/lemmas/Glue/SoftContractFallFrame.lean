import lemmas.Ska.OptMiddleAgr
import lemmas.Ska.RawInvOut
import lemmas.Ska.RawInvCLIJ
import lemmas.Ska.DefFirstRunSoft
import lemmas.Ska.DownParVSteps
import lemmas.Ska.CompFrame

/-! # The plain code's frame from liveness (track S12, README Gaps 38)

Two programs that hold the same blocks `bl` at the labels below `bo`, where every jump of `bl`
stays, run alike from a label `o` below `bo` on registers that agree on the registers live at `o`
(`Raw.Live bl o`): `goJ_live`.  The proof is a lock-step simulation on the paths of `execBlob`
(`Path.Step`, `run_iff_path`), with the relation `LiveCfg` (the same position; at a block's entry
the registers agree on what is live there and the arguments pass the same units, inside a block
on what is live at that point, `LiveAt`).  An op is the one place where the registers that agree
grow: its sources agree, so after a step its destination agrees too (`execPole_agrR`; the
destination need not agree before, unlike `Opt.execPole_agr`).

`PlainFrame` (`Glue/SoftContractFallState.lean`) is then a theorem of three static facts of the
state, `PlainLive`: the entry below `bo`, `JmpLt`, and every register live at the entry in the
unproxied blocks a register of the code's need (`plainFrame_of`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Path Raw Comp

section Frame
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-! ## An op on registers that agree on its sources -/

/-- (track S12) **Two runs of an op that end alike**: both crash, or both give the same tone, trace
and state, and after a step (`%0`) registers that agree on `T`. -/
def StepAg (T : Nat → Prop) : Option (Tone × Map (Option Noun) × Trace × σ) →
    Option (Tone × Map (Option Noun) × Trace × σ) → Prop
  | Option.none, Option.none => True
  | some (a, R, t, s), some (a', R', t', s') => a = a' ∧ t = t' ∧ s = s' ∧ ∀ n, a = Tone.zero n → Agr T R R'
  | _, _ => False

theorem StepAg.mk' {T : Nat → Prop} {a : Tone} {R R' : Map (Option Noun)} {t : Trace} {s : σ}
    (h : ∀ n, a = Tone.zero n → Agr T R R') : StepAg T (some (a, R, t, s)) (some (a, R', t, s)) := by
  show a = a ∧ t = t ∧ s = s ∧ ∀ n, a = Tone.zero n → Agr T R R'
  exact ⟨rfl, rfl, rfl, h⟩

theorem StepAg.none' {T : Nat → Prop} :
    StepAg T (Option.none : Option (Tone × Map (Option Noun) × Trace × σ)) Option.none := trivial

theorem agr_put_dst {S : Nat → Prop} {R R' : Map (Option Noun)} (h : Agr S R R') (d : Nat) (u : Option Noun) :
    Agr (fun k => S k ∨ some d = some k) (HoonMap.put R d u) (HoonMap.put R' d u) := by
  intro k hk
  simp only [HoonMap.get_put]
  split
  · rfl
  · rename_i hne
    exact h k (hk.resolve_right fun e => hne (by simp only [Option.some.injEq] at e; omega))

theorem agr_noDst {S : Nat → Prop} {R R' : Map (Option Noun)} (h : Agr S R R') :
    Agr (fun k => S k ∨ (Option.none : Option Nat) = some k) R R' :=
  fun k hk => h k (hk.resolve_right fun e => by cases e)

theorem afterCall_agrR (st : σ) {S : Nat → Prop} {R R' : Map (Option Noun)} (t : Trace) (d : Nat)
    (h : Agr S R R') (ton : Tone) :
    StepAg (fun k => S k ∨ some d = some k) (afterCall st R t d ton) (afterCall st R' t d ton) := by
  cases ton with
  | zero p => exact StepAg.mk' fun _ _ => agr_put_dst h d _
  | one b => exact StepAg.mk' fun _ e => by cases e
  | two tr => exact StepAg.mk' fun _ e => by cases e

/-- The end of a case of `execPole_agrR`. -/
macro "stepag" : tactic => `(tactic| first
  | exact StepAg.none'
  | exact StepAg.mk' (fun _ _ => agr_put_dst ‹_› _ _)
  | exact StepAg.mk' (fun _ _ => agr_noDst ‹_›)
  | exact StepAg.mk' (fun _ e => Tone.noConfusion e))

/-- (track S12) **An op whose sources lie in `S`**, on registers that agree on `S`, ends alike, and after
a step the registers agree on `S` and the op's destination (`Opt.execPole_agr` asks the destination
too). -/
theorem execPole_agrR (lib : Lib) (O : Oracle σ) (gul : Noun) (st : σ) (p : Pole) {S : Nat → Prop}
    {R R' : Map (Option Noun)} (t : Trace) (h : Agr S R R') (hr : ∀ k ∈ srcs p, S k) :
    StepAg (fun k => S k ∨ aliasDst p = some k) (execPole lib O gul st p R t)
      (execPole lib O gul st p R' t) := by
  have call : ∀ (v : List Nat) (a : Bell) (mono : Bool) (d : Nat), (∀ k ∈ v, S k) →
      StepAg (fun k => S k ∨ some d = some k) ((v.mapM (read · R)).bind fun vs =>
          (O.call st a mono vs t gul).bind fun (ton, st') => afterCall st' R t d ton)
        ((v.mapM (read · R')).bind fun vs =>
          (O.call st a mono vs t gul).bind fun (ton, st') => afterCall st' R' t d ton) := by
    intro v a mono d hv
    rw [h.mapM v hv]
    cases v.mapM (read · R) with
    | none => exact StepAg.none'
    | some vs =>
      simp only [Option.bind_some]
      cases O.call st a mono vs t gul with
      | none => exact StepAg.none'
      | some r => exact afterCall_agrR r.2 t d h r.1
  have call1 : ∀ (s : Nat) (a : Bell) (d : Nat), S s →
      StepAg (fun k => S k ∨ some d = some k) ((read s R).bind fun vs =>
          (O.call st a true [vs] t gul).bind fun (ton, st') => afterCall st' R t d ton)
        ((read s R').bind fun vs =>
          (O.call st a true [vs] t gul).bind fun (ton, st') => afterCall st' R' t d ton) := by
    intro s a d hv
    rw [h.rd hv]
    cases read s R with
    | none => exact StepAg.none'
    | some vs =>
      simp only [Option.bind_some]
      cases O.call st a true [vs] t gul with
      | none => exact StepAg.none'
      | some r => exact afterCall_agrR r.2 t d h r.1
  cases p with
  | imm n d => exact StepAg.mk' fun _ _ => agr_put_dst h d _
  | mov s d =>
    simp only [execPole, localPole, move]
    rw [← h s (hr s (by simp [srcs]))]
    cases HoonMap.get R s <;> simp only [Option.map_none, Option.map_some, Option.bind_none,
      Option.bind_some] <;> stepag
  | inc s d =>
    simp only [execPole, localPole, h.rd (hr s (by simp [srcs]))]
    cases read s R with
    | none => stepag
    | some v => cases v <;> simp only [Option.bind_some, Option.map_some] <;> stepag
  | con a b d =>
    simp only [execPole, localPole, h.rd (hr a (by simp [srcs])), h.rd (hr b (by simp [srcs]))]
    cases read a R <;> cases read b R <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
      Option.map_some] <;> stepag
  | hed s d =>
    simp only [execPole, localPole, h.rd (hr s (by simp [srcs]))]
    cases read s R with
    | none => stepag
    | some v => cases v <;> simp only [Option.bind_some, Option.map_some, Option.map_none] <;> stepag
  | tal s d =>
    simp only [execPole, localPole, h.rd (hr s (by simp [srcs]))]
    cases read s R with
    | none => stepag
    | some v => cases v <;> simp only [Option.bind_some, Option.map_some, Option.map_none] <;> stepag
  | cel q =>
    simp only [execPole, localPole, h.rd (hr q (by simp [srcs]))]
    cases read q R with
    | none => stepag
    | some v => cases v <;> simp only [Option.bind_some, Option.map_some] <;> stepag
  | lob q =>
    simp only [execPole, localPole, h.rd (hr q (by simp [srcs]))]
    cases read q R with
    | none => stepag
    | some v =>
      by_cases hv : v = A 0 ∨ v = A 1 <;> simp only [Option.bind_some, hv, if_true, if_false,
        Option.map_some] <;> stepag
  | equ a b =>
    simp only [execPole, localPole, h.rd (hr a (by simp [srcs])), h.rd (hr b (by simp [srcs]))]
    cases read a R <;> cases read b R <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
      Option.map_some] <;> stepag
  | hsp n f => exact StepAg.mk' fun _ _ => agr_noDst h
  | hse n f => exact StepAg.mk' fun _ _ => agr_noDst h
  | hdp n q f =>
    simp only [execPole, localPole]
    split
    · rw [h.rd (hr q (by simp [srcs]))]
      cases read q R <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some] <;> stepag
    · stepag
  | hde n q f =>
    simp only [execPole, localPole]
    split
    · cases popTrace t <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some] <;> stepag
    · stepag
  | hmp a v f =>
    simp only [execPole, localPole, h.mapM v (fun k hk => hr k (by simpa [srcs] using hk))]
    cases v.mapM (read · R) <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
      Option.map_some] <;> stepag
  | hme a v f =>
    simp only [execPole, localPole]
    cases popTrace t <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
      Option.map_some] <;> stepag
  | hcp n f => exact StepAg.mk' fun _ _ => agr_noDst h
  | hce n f =>
    simp only [execPole, localPole]
    cases popTrace t <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
      Option.map_some] <;> stepag
  | spy e q d =>
    simp only [execPole, localPole]
    split
    · stepag
    · rw [h.rd (hr e (by simp [srcs])), h.rd (hr q (by simp [srcs]))]
      cases read e R <;> cases read q R <;> simp only [Option.bind_none, Option.bind_some, Option.map_none]
      all_goals try stepag
      rename_i ref pax
      cases lib.slam gul (C ref pax) <;> simp only [Option.bind_none, Option.bind_some, Option.map_none]
      · stepag
      rename_i res
      cases scryDecode res <;> simp only [Option.bind_none, Option.bind_some, Option.map_none]
      · stepag
      rename_i dr
      cases dr <;> simp only [Option.map_some] <;> stepag
  | nok u f d =>
    simp only [execPole, h.rd (hr u (by simp [srcs])), h.rd (hr f (by simp [srcs]))]
    cases read u R <;> cases read f R <;> simp only [Option.bind_none, Option.bind_some]
    all_goals try stepag
    rename_i vu vf
    cases O.nok st vu vf gul <;> simp only [Option.bind_none, Option.bind_some]
    · stepag
    rename_i r; obtain ⟨ton, st'⟩ := r
    cases ton <;> simp only <;> stepag
  | cal a v d => exact call v a false d (fun k hk => hr k (by simpa [srcs] using hk))
  | caf a v d n => exact call v a false d (fun k hk => hr k (by simpa [srcs] using hk))
  | cam a v d k => exact call v a false d (fun k' hk => hr k' (by simpa [srcs] using hk))
  | csl a s d => exact call1 s a d (hr s (by simp [srcs]))
  | csf a s d n => exact call1 s a d (hr s (by simp [srcs]))
  | csm a s d k => exact call1 s a d (hr s (by simp [srcs]))

/-! ## Liveness inside a block -/

/-- (track S12) **Live after a point of a block**: read by the ops `body` before they define it, or not
defined by them and read by the end `fin` or live at a target of its jumps (`Raw.Live`). -/
def LiveAt (bl : Map Blob) (body : List Pole) (fin : Termin) (r : Nat) : Prop :=
  OpsRF body r ∨ (r ∉ defsOf body ∧ (r ∈ finRegs fin ∨ ∃ j ∈ getJmps fin, Live bl j.there r))

theorem live_of_liveAt {bl : Map Blob} {k r : Nat} {b : Blob} (hb : HoonMap.get bl k = some b)
    (h : LiveAt bl b.body b.fin r) (hp : r ∉ b.par) : Live bl k r := by
  rcases h with h | ⟨hd, h | ⟨j, hj, hl⟩⟩
  · exact Live.here hb ⟨hp, Or.inl h⟩
  · exact Live.here hb ⟨hp, Or.inr ⟨hd, h⟩⟩
  · exact Live.next hb hj hl (fun hm => (mem_blockDefs.mp hm).elim hp hd)

theorem agr_symm {S : Nat → Prop} {R R' : Map (Option Noun)} (h : Agr S R R') : Agr S R' R :=
  fun k hk => (h k hk).symm

/-- (track S12) **The relation of the simulation**: `x` and `x` on the registers `R'` are at a label
below `bo`, whose block in `bl` is `b0`; at its entry (`x.b = b0`) the registers agree on what is
live there and the arguments pass the same units; inside it (after the pass) they agree on what is
live at that point. -/
def LiveCfg (bl : Map Blob) (bo : Nat) (x : Cfg σ Map) (R' : Map (Option Noun)) : Prop :=
  x.lab < bo ∧ x.params.map (argU x.regs) = x.params.map (argU R') ∧
  ∃ b0, HoonMap.get bl x.lab = some b0 ∧
    ((x.b = b0 ∧ Agr (Live bl x.lab) x.regs R') ∨
     (x.params = [] ∧ x.b.par = [] ∧ x.b.fin = b0.fin ∧ Agr (LiveAt bl x.b.body x.b.fin) x.regs R'))

theorem LiveCfg.symm {bl : Map Blob} {bo : Nat} {x : Cfg σ Map} {R' : Map (Option Noun)}
    (h : LiveCfg bl bo x R') : LiveCfg bl bo { x with regs := R' } x.regs := by
  obtain ⟨hl, ha, b0, hb, H⟩ := h
  exact ⟨hl, ha.symm, b0, hb, H.imp (fun h => ⟨h.1, agr_symm h.2⟩)
    (fun h => ⟨h.1, h.2.1, h.2.2.1, agr_symm h.2.2.2⟩)⟩

theorem LiveCfg.flat {bl : Map Blob} {bo : Nat} {x : Cfg σ Map} {R' : Map (Option Noun)}
    (h : LiveCfg bl bo x R') (hp : x.params = []) (hq : x.b.par = []) :
    ∃ b0, HoonMap.get bl x.lab = some b0 ∧ x.b.fin = b0.fin ∧
      Agr (LiveAt bl x.b.body x.b.fin) x.regs R' := by
  obtain ⟨-, -, b0, hb, H | H⟩ := h
  · obtain ⟨e, A⟩ := H
    refine ⟨b0, hb, by rw [e], fun r hr => A r (live_of_liveAt hb (by rw [e] at hr; exact hr) ?_)⟩
    rw [← e, hq]; simp
  · exact ⟨b0, hb, H.2.2.1, H.2.2.2⟩

/-! ## Ends and jumps on registers that agree on what they read -/

theorem taken_agr {S : Nat → Prop} {R R' : Map (Option Noun)} (h : Agr S R R') (fin : Termin)
    (hr : ∀ k ∈ finRegs fin, S k) : taken R' fin = taken R fin := by
  cases fin with
  | lti n s z o => simp only [taken]; rw [h.rd (hr s (by simp [finRegs]))]
  | clq s z o => simp only [taken]; rw [h.rd (hr s (by simp [finRegs]))]
  | eqq l r z o => simp only [taken]; rw [h.rd (hr l (by simp [finRegs])), h.rd (hr r (by simp [finRegs]))]
  | brn s z o => simp only [taken]; rw [h.rd (hr s (by simp [finRegs]))]
  | brz s z o => simp only [taken]; rw [h.rd (hr s (by simp [finRegs]))]
  | _ => rfl

theorem mem_finRegs_of_jmp {fin : Termin} {j : Jmp} {k : Nat} (hj : j ∈ getJmps fin) (hk : some k ∈ j.args) :
    k ∈ finRegs fin := by
  have hk' : k ∈ jmpRegs j := List.mem_filterMap.mpr ⟨some k, hk, rfl⟩
  cases fin <;> simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
  all_goals first
    | (rcases hj with rfl | rfl <;> simp [finRegs, hk'])
    | (subst hj; simp [finRegs, hk'])

theorem endOf_live {bl : Map Blob} {bo : Nat} {lib : Lib} {O : Oracle σ} {gul : Noun} {x : Cfg σ Map}
    {R' : Map (Option Noun)} (h : LiveCfg bl bo x R') :
    endOf lib O gul x = endOf lib O gul { x with regs := R' } := by
  unfold endOf
  by_cases hq : x.params ≠ [] ∨ x.b.par ≠ []
  · rw [if_pos hq, if_pos hq]
  rw [if_neg hq, if_neg hq]
  simp only [not_or, ne_eq, Decidable.not_not] at hq
  obtain ⟨b0, -, -, A⟩ := h.flat hq.1 hq.2
  rcases hb : x.b.body with _ | ⟨p, rest⟩
  · rw [hb] at A
    have F : ∀ k ∈ finRegs x.b.fin, LiveAt bl [] x.b.fin k := fun k hk => Or.inr ⟨by simp [defsOf], Or.inl hk⟩
    revert A F
    cases x.b.fin with
    | brn r z o => intro A F; simp only; rw [A.rd (F r (by simp [finRegs]))]
    | jmp a v => intro A F; simp only; rw [A.mapM v (fun k hk => F k (by simpa [finRegs] using hk))]
    | jmf a v n => intro A F; simp only; rw [A.mapM v (fun k hk => F k (by simpa [finRegs] using hk))]
    | jsp a r => intro A F; simp only; rw [A.rd (F r (by simp [finRegs]))]
    | jsf a r n => intro A F; simp only; rw [A.rd (F r (by simp [finRegs]))]
    | don r => intro A F; simp only; rw [A.rd (F r (by simp [finRegs]))]
    | _ => intro _ _; rfl
  · rw [hb] at A
    have E := execPole_agrR lib O gul x.st p (S := LiveAt bl (p :: rest) x.b.fin) x.t A
      (fun k hk => Or.inl (Or.inl (mem_aliasReads.mpr hk)))
    simp only
    revert E
    cases execPole lib O gul x.st p x.regs x.t <;> cases execPole lib O gul x.st p R' x.t
    · intro _; rfl
    · intro E; exact E.elim
    · intro E; exact E.elim
    · rename_i r1 r2
      obtain ⟨a, R1, t1, s1⟩ := r1
      obtain ⟨a', R1', t1', s1'⟩ := r2
      rintro ⟨rfl, rfl, rfl, -⟩
      cases a <;> rfl

/-! ## The simulation -/

theorem step_live {bl : Map Blob} {bo : Nat} {lib : Lib} {O : Oracle σ} {gul : Noun} {c c' : Straight Map}
    (hJ : ∀ k b j, HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there < bo)
    (hc : ∀ k, k < bo → HoonMap.get c.blocks k = HoonMap.get bl k)
    (hc' : ∀ k, k < bo → HoonMap.get c'.blocks k = HoonMap.get bl k)
    {x y : Cfg σ Map} {e : List (Nat × Nat)} (hs : Step lib O c gul x e y) {R' : Map (Option Noun)}
    (hx : LiveCfg bl bo x R') :
    ∃ R'', Step lib O c' gul { x with regs := R' } e { y with regs := R'' } ∧ LiveCfg bl bo y R'' := by
  cases hs with
  | pass hne hR =>
    obtain ⟨hl, ha, b0, hb, H⟩ := hx
    rcases H with ⟨e0, A⟩ | ⟨hp, hq, -⟩
    · unfold evalPass at hR
      split at hR
      · rename_i hcnd
        have dis : ∀ a ∈ x.params, ∀ k, a = some k → k ∉ x.b.par := by
          intro a ha' k hk hkp
          have := List.all_eq_true.mp hcnd a ha'
          subst hk
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
          exact this hkp
        obtain ⟨R'', hR'', hP⟩ := (passLoop_agr x.params x.params x.b.par x.regs R' dis dis ha).fwd hR
        refine ⟨R'', Step.pass hne (by unfold evalPass; rw [if_pos hcnd]; exact hR''), hl, rfl, b0, hb,
          Or.inr ⟨rfl, rfl, by rw [e0], fun r hr => ?_⟩⟩
        by_cases hp : r ∈ x.b.par
        · exact hP r hp
        · rw [Comp.evalPassLoop_frame _ _ _ _ hR r hp, Comp.evalPassLoop_frame _ _ _ _ hR'' r hp]
          exact A r (live_of_liveAt hb (by rw [e0] at hr; exact hr) (by rw [← e0]; exact hp))
      · cases hR
    · exact (hne.elim (fun h => h hp) (fun h => h hq)).elim
  | op hp hq hbd hex =>
    obtain ⟨b0, hb, hf, A⟩ := hx.flat hp hq
    rename_i p rest n R t' st'
    have E := execPole_agrR lib O gul x.st p (S := LiveAt bl (p :: rest) x.b.fin) x.t (by rw [hbd] at A; exact A)
      (fun k hk => Or.inl (Or.inl (mem_aliasReads.mpr hk)))
    rw [hex] at E
    revert E
    cases e2 : execPole lib O gul x.st p R' x.t with
    | none => intro E; exact E.elim
    | some r2 =>
      obtain ⟨a', R'', t'', st''⟩ := r2
      rintro ⟨rfl, rfl, rfl, H⟩
      refine ⟨R'', Step.op hp hq hbd e2, hx.1, by simp only [hp, List.map_nil], b0, hb, Or.inr ⟨hp, hq, hf, fun r hr => ?_⟩⟩
      apply H n rfl
      by_cases hd : aliasDst p = some r
      · exact Or.inr hd
      · left
        rcases hr with hr | ⟨hd', hr⟩
        · exact Or.inl (Or.inr ⟨hd, hr⟩)
        · refine Or.inr ⟨fun hm => ?_, hr⟩
          rw [defsOf_cons, List.mem_append] at hm
          rcases hm with hm | hm
          · exact hd (by cases e : aliasDst p <;> simp_all)
          · exact hd' hm
  | jump hp hq hbd htk hgb =>
    rename_i j b'
    obtain ⟨b0, hb, hf, A⟩ := hx.flat hp hq
    rw [hbd] at A
    have hj : j ∈ getJmps x.b.fin := Opt.taken_mem htk
    have hlt : j.there < bo := hJ _ _ _ hb (by rw [← hf]; exact hj)
    have htk' : taken R' x.b.fin = some j := by
      rw [taken_agr A x.b.fin (fun k hk => Or.inr ⟨by simp [defsOf], Or.inl hk⟩)]; exact htk
    have hgb' : HoonMap.get c'.blocks j.there = some b' := by rw [hc' _ hlt, ← hc _ hlt]; exact hgb
    refine ⟨R', Step.jump hp hq hbd htk' hgb', hlt, ?_, b', by rw [← hc _ hlt]; exact hgb,
      Or.inl ⟨rfl, fun r hr => A r (Or.inr ⟨by simp [defsOf], Or.inr ⟨j, hj, hr⟩⟩)⟩⟩
    refine List.map_congr_left fun a ha => ?_
    cases a with
    | none => rfl
    | some k => exact A k (Or.inr ⟨by simp [defsOf], Or.inl (mem_finRegs_of_jmp hj ha)⟩)

theorem steps_live {bl : Map Blob} {bo : Nat} {lib : Lib} {O : Oracle σ} {gul : Noun} {c c' : Straight Map}
    (hJ : ∀ k b j, HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there < bo)
    (hc : ∀ k, k < bo → HoonMap.get c.blocks k = HoonMap.get bl k)
    (hc' : ∀ k, k < bo → HoonMap.get c'.blocks k = HoonMap.get bl k)
    {x y : Cfg σ Map} {es : List (Nat × Nat)} (hs : Steps lib O c gul x es y) :
    ∀ {R' : Map (Option Noun)}, LiveCfg bl bo x R' →
      ∃ R'', Steps lib O c' gul { x with regs := R' } es { y with regs := R'' } ∧ LiveCfg bl bo y R'' := by
  induction hs with
  | refl x => intro R' h; exact ⟨R', Steps.refl _, h⟩
  | step s1 _ ih =>
    intro R' h
    obtain ⟨R1, s1', h1⟩ := step_live hJ hc hc' s1 h
    obtain ⟨R2, s2', h2⟩ := ih h1
    exact ⟨R2, Steps.step s1' s2', h2⟩

theorem run_live_some {bl : Map Blob} {bo : Nat} {lib : Lib} {O : Oracle σ} {gul : Noun} {c c' : Straight Map}
    (hJ : ∀ k b j, HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there < bo)
    (hc : ∀ k, k < bo → HoonMap.get c.blocks k = HoonMap.get bl k)
    (hc' : ∀ k, k < bo → HoonMap.get c'.blocks k = HoonMap.get bl k)
    {x : Cfg σ Map} {R' : Map (Option Noun)} (hx : LiveCfg bl bo x R') {r : Tone × σ}
    (h : run lib O c gul x = some r) : run lib O c' gul { x with regs := R' } = some r := by
  obtain ⟨es, y, hs, he⟩ := (run_iff_path x r).1 h
  obtain ⟨R'', hs', hy⟩ := steps_live hJ hc hc' hs hx
  exact (run_iff_path _ r).2 ⟨es, _, hs', by rw [← endOf_live hy]; exact he⟩

/-- (track S12) **A run in a program that holds `bl` below `bo`** depends only on the registers the
simulation relates: the same in any other such program. -/
theorem run_live {bl : Map Blob} {bo : Nat} {lib : Lib} {O : Oracle σ} {gul : Noun} {c c' : Straight Map}
    (hJ : ∀ k b j, HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there < bo)
    (hc : ∀ k, k < bo → HoonMap.get c.blocks k = HoonMap.get bl k)
    (hc' : ∀ k, k < bo → HoonMap.get c'.blocks k = HoonMap.get bl k)
    {x : Cfg σ Map} {R' : Map (Option Noun)} (hx : LiveCfg bl bo x R') :
    run lib O c gul x = run lib O c' gul { x with regs := R' } := by
  cases e : run lib O c gul x with
  | some r => exact (run_live_some hJ hc hc' hx e).symm
  | none =>
    cases e' : run lib O c' gul { x with regs := R' } with
    | none => rfl
    | some r =>
      have h' : run lib O c gul x = some r := run_live_some hJ hc' hc hx.symm e'
      rw [e] at h'; cases h'

/-- (track S12) **THE FRAME BY LIVENESS**: two programs that hold the blocks `bl` at the labels below
`bo`, where every jump of `bl` stays, run alike from `o < bo` on registers that agree on the registers
live at `o`. -/
theorem goJ_live {bl : Map Blob} {bo o : Nat} {lib : Lib} {O : Oracle σ} {gul : Noun} {c1 c2 : Straight Map}
    (hJ : ∀ k b j, HoonMap.get bl k = some b → j ∈ getJmps b.fin → j.there < bo) (ho : o < bo)
    (hc1 : ∀ k, k < bo → HoonMap.get c1.blocks k = HoonMap.get bl k)
    (hc2 : ∀ k, k < bo → HoonMap.get c2.blocks k = HoonMap.get bl k)
    {st : σ} {t : Trace} {R1 R2 : Map (Option Noun)} (hA : Agr (Live bl o) R1 R2) :
    goJ lib O c1 gul st R1 t (jmp0 o) = goJ lib O c2 gul st R2 t (jmp0 o) := by
  unfold goJ
  simp only [jmp0]
  rw [hc1 o ho, hc2 o ho]
  cases e : HoonMap.get bl o with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    exact run_live (x := ⟨o, b, [], R1, t, st⟩) hJ hc1 hc2 ⟨ho, rfl, b, e, Or.inl ⟨rfl, hA⟩⟩

/-- (track S12) **Two register files that hold one noun as a need asks agree on its registers.** -/
theorem holdsN_get : ∀ (ned : Need) {R1 R2 : Map (Option Noun)} {x : Noun} {y : Nat},
    HoldsN ned R1 x → HoldsN ned R2 x → NMem ned y → HoonMap.get R1 y = HoonMap.get R2 y
  | Need.none, _, _, _, _, _, _, hm => by simp [NMem] at hm
  | Need.this r, _, _, _, _, h1, h2, hm => by
    simp only [NMem] at hm; subst hm
    simp only [HoldsN] at h1 h2
    rw [read_eq_some.mp h1, read_eq_some.mp h2]
  | Need.pair p q, _, _, Noun.cell a b, _, h1, h2, hm => by
    rcases hm with hm | hm
    · exact holdsN_get p h1.1 h2.1 hm
    · exact holdsN_get q h1.2 h2.2 hm
  | Need.pair _ _, _, _, Noun.atom _, _, h1, _, _ => by simp [HoldsN] at h1
  | Need.both r p q, _, _, Noun.cell a b, _, h1, h2, hm => by
    rcases hm with rfl | hm | hm
    · rw [read_eq_some.mp h1.1, read_eq_some.mp h2.1]
    · exact holdsN_get p h1.2.1 h2.2.1 hm
    · exact holdsN_get q h1.2.2 h2.2.2 hm
  | Need.both _ _ _, _, _, Noun.atom _, _, h1, _, _ => by simp [HoldsN] at h1

end Frame

#check @holdsN_get
#check @StepAg
#check @execPole_agrR
#check @LiveAt
#check @LiveCfg
#check @endOf_live
#check @step_live
#check @run_live
#check @goJ_live
#print axioms execPole_agrR
#print axioms goJ_live

end Glue
end SkaModel
end Formalization
