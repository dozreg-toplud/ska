import lemmas.RunS.RunSoftEmitSeg
import lemmas.RunS.RunBlurTrace

/-! # `runSoft` does not read the content of mean frames (Fable 5.2, 2026-12-17, track RN1, twenty-fifth run)

For the deferred `%mean` of `+soft-emit` (kind 2): after a failed try the open code pushes the subject of
`subjectOf` as the trap and the closed code pushes the noun that `+soft-cons` builds, so the two traces are the
same up to the content of mean frames only.  Here: a run of one code from one store in two such traces gives two
results that are the same up to that content, where the oracle is blind to it (`OracleBlind`, clause (b)) and the
hooks are (`Hook.Blur`).

1. `LB`, `TB`: an op in two traces; `localPole_blur`, `execPole_blur`, `runOps_blur`.
2. `BB`, `OB`, `finStep_blur`, `Hook.Blur`, `stepX_blur`: a block in two traces.
3. `runSoft_blur`: the run, by `runSoft_sim_le`.
4. `softX_blur`: the hooks of a state are blind.

Nothing here is executed. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. An op in two traces -/

theorem blur_zero_inv {v : Noun} {t : Tone} (h : blur (some (Tone.zero v)) = blur (some t)) : t = Tone.zero v := by
  cases t with
  | zero q => simp [blur] at h; rw [h]
  | one b => simp [blur] at h
  | two b => simp [blur] at h

theorem blur_one_inv {v : Noun} {t : Tone} (h : blur (some (Tone.one v)) = blur (some t)) : t = Tone.one v := by
  cases t with
  | zero q => simp [blur] at h
  | one b => simp [blur] at h; rw [h]
  | two b => simp [blur] at h

theorem blur_two_inv {b : Trace} {t : Tone} (h : blur (some (Tone.two b)) = blur (some t)) :
    ∃ b', t = Tone.two b' ∧ b.map blurFrame = b'.map blurFrame := by
  cases t with
  | zero q => simp [blur] at h
  | one b' => simp [blur] at h
  | two b' => exact ⟨b', rfl, by simpa [blur] using h⟩

/-- What a local op gives in two traces: stuck in both, or the same store and two outcomes and traces that are
the same up to the content of mean frames. -/
def LB : Option (Tone × Regs × Trace) → Option (Tone × Regs × Trace) → Prop
  | none, none => True
  | some x, some y => blur (some x.1) = blur (some y.1) ∧ x.2.1 = y.2.1 ∧
      x.2.2.map blurFrame = y.2.2.map blurFrame
  | _, _ => False

/-- What an op gives in two traces. -/
def TB : Option (Tone × Regs × Trace × σ) → Option (Tone × Regs × Trace × σ) → Prop
  | none, none => True
  | some x, some y => blur (some x.1) = blur (some y.1) ∧ x.2.1 = y.2.1 ∧
      x.2.2.1.map blurFrame = y.2.2.1.map blurFrame ∧ x.2.2.2 = y.2.2.2
  | _, _ => False

theorem LB.bind {α : Type} (o : Option α) {f f' : α → Option (Tone × Regs × Trace)}
    (h : ∀ a, LB (f a) (f' a)) : LB (o.bind f) (o.bind f') := by
  cases o with
  | none => trivial
  | some a => exact h a

theorem TB.bind {α : Type} (o : Option α) {f f' : α → Option (Tone × Regs × Trace × σ)}
    (h : ∀ a, TB (f a) (f' a)) : TB (o.bind f) (o.bind f') := by
  cases o with
  | none => trivial
  | some a => exact h a

theorem TB.of_LB (st : σ) {x y : Option (Tone × Regs × Trace)} (h : LB x y) :
    TB (x.map fun (ton, regs', trace') => (ton, regs', trace', st))
      (y.map fun (ton, regs', trace') => (ton, regs', trace', st)) := by
  cases x with
  | none =>
    cases y with
    | none => trivial
    | some b => exact h.elim
  | some a =>
    cases y with
    | none => exact h.elim
    | some b => exact ⟨h.1, h.2.1, h.2.2, rfl⟩

theorem pop_blur {tr tr' : Trace} (h : tr.map blurFrame = tr'.map blurFrame) (m : Regs) :
    LB ((popTrace tr).bind fun t => some (Tone.zero (A 0), m, t))
      ((popTrace tr').bind fun t => some (Tone.zero (A 0), m, t)) := by
  cases tr with
  | nil =>
    cases tr' with
    | nil => trivial
    | cons b t' => simp at h
  | cons a t =>
    cases tr' with
    | nil => simp at h
    | cons b t' =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact ⟨rfl, rfl, h.2⟩

/-- **A local op does not read the content of mean frames.** -/
theorem localPole_blur {tr tr' : Trace} (h : tr.map blurFrame = tr'.map blurFrame) (scry : Noun) (p : Pole)
    (m : Regs) : LB (localPole libT scry p m tr) (localPole libT scry p m tr') := by
  have hboom : ∀ m2 : Regs, LB (some (Tone.two tr, m2, tr)) (some (Tone.two tr', m2, tr')) :=
    fun m2 => ⟨blur_two h, rfl, h⟩
  have hfine : ∀ (v : Noun) (m2 : Regs), LB (some (Tone.zero v, m2, tr)) (some (Tone.zero v, m2, tr')) :=
    fun v m2 => ⟨rfl, rfl, h⟩
  cases p with
  | imm n d => exact hfine _ _
  | mov s d => exact LB.bind (move s d m) (fun r => hfine _ _)
  | inc s d =>
    refine LB.bind (read s m) (fun v => ?_)
    cases v with
    | atom a => exact hfine _ _
    | cell _ _ => exact hboom _
  | con hh t d => exact LB.bind (read hh m) (fun _ => LB.bind (read t m) (fun _ => hfine _ _))
  | hed s d =>
    refine LB.bind (read s m) (fun v => ?_)
    cases v with
    | atom a => trivial
    | cell _ _ => exact hfine _ _
  | tal s d =>
    refine LB.bind (read s m) (fun v => ?_)
    cases v with
    | atom a => trivial
    | cell _ _ => exact hfine _ _
  | cel p =>
    refine LB.bind (read p m) (fun v => ?_)
    cases v with
    | atom a => exact hboom _
    | cell _ _ => exact hfine _ _
  | lob p =>
    refine LB.bind (read p m) (fun v => ?_)
    by_cases hv : v = A 0 ∨ v = A 1
    · show LB (if v = A 0 ∨ v = A 1 then _ else _) (if v = A 0 ∨ v = A 1 then _ else _)
      rw [if_pos hv, if_pos hv]; exact hfine _ _
    · show LB (if v = A 0 ∨ v = A 1 then _ else _) (if v = A 0 ∨ v = A 1 then _ else _)
      rw [if_neg hv, if_neg hv]; exact hboom _
  | equ l r => exact LB.bind (read l m) (fun _ => LB.bind (read r m) (fun _ => hfine _ _))
  | hsp n f => exact hfine _ _
  | hse n f => exact hfine _ _
  | hdp n p f =>
    show LB (if stopTag n then _ else _) (if stopTag n then _ else _)
    cases stopTag n with
    | true =>
      simp only [if_true]
      exact LB.bind (read p m) (fun v => ⟨rfl, rfl, by simp [h]⟩)
    | false => exact hfine _ _
  | hde n p f =>
    show LB (if stopTag n then _ else _) (if stopTag n then _ else _)
    cases stopTag n with
    | true => exact pop_blur h m
    | false => exact hfine _ _
  | hmp a v f => exact LB.bind (v.mapM (read · m)) (fun vs => ⟨rfl, rfl, by simp [h]⟩)
  | hme a v f => exact pop_blur h m
  | hcp n f => exact ⟨rfl, rfl, by simp [h]⟩
  | hce n f => exact pop_blur h m
  | spy e p d =>
    show LB (if scry = A 0 then _ else _) (if scry = A 0 then _ else _)
    by_cases hs : scry = A 0
    · rw [if_pos hs, if_pos hs]; exact hboom _
    · rw [if_neg hs, if_neg hs]
      refine LB.bind (read e m) (fun ref => LB.bind (read p m) (fun pax => LB.bind _ (fun res =>
        LB.bind _ (fun dr => ?_))))
      cases dr with
      | block => exact ⟨rfl, rfl, h⟩
      | hunk => exact ⟨blur_two (by simp [h]), rfl, by simp [h]⟩
      | val v => exact hfine _ _
  | nok u f d => trivial
  | cal a v d => trivial
  | caf a v d n => trivial
  | cam a v d k => trivial
  | csl a s d => trivial
  | csf a s d n => trivial
  | csm a s d k => trivial

/-- A call of the oracle in two traces, then `afterCall`. -/
theorem call_blur {O : Oracle σ} {need : Bell → Option NeedOrd} (hB : OracleBlind O need) {tr tr' : Trace}
    (h : tr.map blurFrame = tr'.map blurFrame) (scry : Noun) (st : σ) (a : Bell) (sub : Bool) (vs : List Noun)
    (m : Regs) (d : Nat) :
    TB ((O.call st a sub vs tr scry).bind fun (ton, st') => afterCall st' m tr d ton)
      ((O.call st a sub vs tr' scry).bind fun (ton, st') => afterCall st' m tr' d ton) := by
  obtain ⟨h1, h2⟩ := hB.2 st a sub vs tr tr' scry h
  cases c1 : O.call st a sub vs tr scry with
  | none =>
    cases c2 : O.call st a sub vs tr' scry with
    | none => trivial
    | some r2 => rw [c1, c2] at h2; cases h2
  | some r1 =>
    cases c2 : O.call st a sub vs tr' scry with
    | none => rw [c1, c2] at h2; cases h2
    | some r2 =>
      rw [c1, c2] at h1 h2
      obtain ⟨t1, s1⟩ := r1
      obtain ⟨t2, s2⟩ := r2
      have es : s1 = s2 := Option.some.inj h2
      subst es
      have hb : blur (some t1) = blur (some t2) := h1
      cases t1 with
      | zero p =>
        rw [blur_zero_inv hb]
        exact ⟨rfl, rfl, h, rfl⟩
      | one b =>
        rw [blur_one_inv hb]
        exact ⟨rfl, rfl, h, rfl⟩
      | two b =>
        obtain ⟨b', e, hbb⟩ := blur_two_inv hb
        rw [e]
        exact ⟨blur_two hbb, rfl, h, rfl⟩

/-- **An op does not read the content of mean frames**, where the oracle does not. -/
theorem execPole_blur {O : Oracle σ} {need : Bell → Option NeedOrd} (hB : OracleBlind O need) {tr tr' : Trace}
    (h : tr.map blurFrame = tr'.map blurFrame) (scry : Noun) (st : σ) (p : Pole) (m : Regs) :
    TB (execPole libT O scry st p m tr) (execPole libT O scry st p m tr') := by
  cases p with
  | nok u f d =>
    refine TB.bind (read u m) (fun vu => TB.bind (read f m) (fun vf => TB.bind (O.nok st vu vf scry) (fun r => ?_)))
    obtain ⟨ton, st'⟩ := r
    cases ton with
    | zero p => exact ⟨rfl, rfl, h, rfl⟩
    | one b => exact ⟨rfl, rfl, h, rfl⟩
    | two t => exact ⟨blur_two (by simp [h]), rfl, h, rfl⟩
  | cal a v d => exact TB.bind (v.mapM (read · m)) (fun vs => call_blur hB h scry st a false vs m d)
  | caf a v d n => exact TB.bind (v.mapM (read · m)) (fun vs => call_blur hB h scry st a false vs m d)
  | cam a v d k => exact TB.bind (v.mapM (read · m)) (fun vs => call_blur hB h scry st a false vs m d)
  | csl a s d => exact TB.bind (read s m) (fun vs => call_blur hB h scry st a true [vs] m d)
  | csf a s d n => exact TB.bind (read s m) (fun vs => call_blur hB h scry st a true [vs] m d)
  | csm a s d k => exact TB.bind (read s m) (fun vs => call_blur hB h scry st a true [vs] m d)
  | imm n d => exact TB.of_LB st (localPole_blur h scry (Pole.imm n d) m)
  | mov s d => exact TB.of_LB st (localPole_blur h scry (Pole.mov s d) m)
  | inc s d => exact TB.of_LB st (localPole_blur h scry (Pole.inc s d) m)
  | con hh t d => exact TB.of_LB st (localPole_blur h scry (Pole.con hh t d) m)
  | hed s d => exact TB.of_LB st (localPole_blur h scry (Pole.hed s d) m)
  | tal s d => exact TB.of_LB st (localPole_blur h scry (Pole.tal s d) m)
  | cel p => exact TB.of_LB st (localPole_blur h scry (Pole.cel p) m)
  | lob p => exact TB.of_LB st (localPole_blur h scry (Pole.lob p) m)
  | equ l r => exact TB.of_LB st (localPole_blur h scry (Pole.equ l r) m)
  | hsp n f => exact TB.of_LB st (localPole_blur h scry (Pole.hsp n f) m)
  | hse n f => exact TB.of_LB st (localPole_blur h scry (Pole.hse n f) m)
  | hdp n p f => exact TB.of_LB st (localPole_blur h scry (Pole.hdp n p f) m)
  | hde n p f => exact TB.of_LB st (localPole_blur h scry (Pole.hde n p f) m)
  | hmp a v f => exact TB.of_LB st (localPole_blur h scry (Pole.hmp a v f) m)
  | hme a v f => exact TB.of_LB st (localPole_blur h scry (Pole.hme a v f) m)
  | hcp n f => exact TB.of_LB st (localPole_blur h scry (Pole.hcp n f) m)
  | hce n f => exact TB.of_LB st (localPole_blur h scry (Pole.hce n f) m)
  | spy e p d => exact TB.of_LB st (localPole_blur h scry (Pole.spy e p d) m)

/-- **Ops do not read the content of mean frames.** -/
theorem runOps_blur {O : Oracle σ} {need : Bell → Option NeedOrd} (hB : OracleBlind O need) (scry : Noun) :
    ∀ (ops : List Pole) (st : σ) (m : Regs) (tr tr' : Trace), tr.map blurFrame = tr'.map blurFrame →
      TB (runOps O scry st m tr ops) (runOps O scry st m tr' ops)
  | [], st, m, tr, tr', h => ⟨rfl, rfl, h, rfl⟩
  | p :: rest, st, m, tr, tr', h => by
    have hp := execPole_blur hB h scry st p m
    simp only [runOps]
    cases e1 : execPole libT O scry st p m tr with
    | none =>
      cases e2 : execPole libT O scry st p m tr' with
      | none => trivial
      | some y => rw [e1, e2] at hp; exact hp.elim
    | some x =>
      cases e2 : execPole libT O scry st p m tr' with
      | none => rw [e1, e2] at hp; exact hp.elim
      | some y =>
        rw [e1, e2] at hp
        obtain ⟨t1, m1, tr1, s1⟩ := x
        obtain ⟨t2, m2, tr2, s2⟩ := y
        obtain ⟨hb, em, htr, es⟩ := hp
        simp only at hb em htr es
        subst em; subst es
        simp only [Option.bind_some]
        cases t1 with
        | zero v =>
          rw [blur_zero_inv hb]
          exact runOps_blur hB scry rest s1 m1 tr1 tr2 htr
        | one b =>
          rw [blur_one_inv hb]
          exact ⟨rfl, rfl, htr, rfl⟩
        | two b =>
          obtain ⟨b', e, hbb⟩ := blur_two_inv hb
          rw [e]
          exact ⟨blur_two hbb, rfl, htr, rfl⟩

/-! ## 2. A block in two traces -/

/-- Two outcomes of a block in two traces: two results that are the same up to the content of mean frames, or
the same state, store and jump with two such traces. -/
def BB : BOut σ → BOut σ → Prop
  | .inl r, .inl r' => blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2
  | .inr p, .inr q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1.map blurFrame = q.2.2.1.map blurFrame ∧
      p.2.2.2 = q.2.2.2
  | _, _ => False

def OB : Option (BOut σ) → Option (BOut σ) → Prop
  | none, none => True
  | some x, some y => BB x y
  | _, _ => False

theorem OB.bind {α : Type} (o : Option α) {f f' : α → Option (BOut σ)} (h : ∀ a, OB (f a) (f' a)) :
    OB (o.bind f) (o.bind f') := by
  cases o with
  | none => trivial
  | some a => exact h a

/-- A call of the oracle that ends the block, in two traces. -/
theorem jump_blur {O : Oracle σ} {need : Bell → Option NeedOrd} (hB : OracleBlind O need) {tr tr' : Trace}
    (h : tr.map blurFrame = tr'.map blurFrame) (scry : Noun) (st : σ) (a : Bell) (sub : Bool) (vs : List Noun) :
    OB ((O.call st a sub vs tr scry).map Sum.inl) ((O.call st a sub vs tr' scry).map Sum.inl) := by
  obtain ⟨h1, h2⟩ := hB.2 st a sub vs tr tr' scry h
  cases c1 : O.call st a sub vs tr scry with
  | none =>
    cases c2 : O.call st a sub vs tr' scry with
    | none => trivial
    | some r2 => rw [c1, c2] at h2; cases h2
  | some r1 =>
    cases c2 : O.call st a sub vs tr' scry with
    | none => rw [c1, c2] at h2; cases h2
    | some r2 =>
      rw [c1, c2] at h1 h2
      exact ⟨h1, Option.some.inj h2⟩

/-- **A terminator does not read the content of mean frames.** -/
theorem finStep_blur {O : Oracle σ} {need : Bell → Option NeedOrd} (hB : OracleBlind O need) {tr tr' : Trace}
    (h : tr.map blurFrame = tr'.map blurFrame) (scry : Noun) (fin : Termin) (st : σ) (m : Regs) :
    OB (finStep O scry fin st m tr) (finStep O scry fin st m tr') := by
  cases fin with
  | lti n r z o => exact OB.bind (read r m) (fun v => ⟨rfl, rfl, h, rfl⟩)
  | clq r z o => exact OB.bind (read r m) (fun v => ⟨rfl, rfl, h, rfl⟩)
  | eqq l r z o => exact OB.bind (read l m) (fun x => OB.bind (read r m) (fun y => ⟨rfl, rfl, h, rfl⟩))
  | brn r z o =>
    refine OB.bind (read r m) (fun v => ?_)
    by_cases h0 : v = A 0
    · show OB (if v = A 0 then _ else _) (if v = A 0 then _ else _)
      rw [if_pos h0, if_pos h0]; exact ⟨rfl, rfl, h, rfl⟩
    · show OB (if v = A 0 then _ else _) (if v = A 0 then _ else _)
      rw [if_neg h0, if_neg h0]
      by_cases h1 : v = A 1
      · rw [if_pos h1, if_pos h1]; exact ⟨rfl, rfl, h, rfl⟩
      · rw [if_neg h1, if_neg h1]; exact ⟨blur_two h, rfl⟩
  | brz r z o => exact OB.bind (read r m) (fun v => ⟨rfl, rfl, h, rfl⟩)
  | hop t => exact ⟨rfl, rfl, h, rfl⟩
  | jmp a v => exact OB.bind (v.mapM (read · m)) (fun vs => jump_blur hB h scry st a false vs)
  | jmf a v n => exact OB.bind (v.mapM (read · m)) (fun vs => jump_blur hB h scry st a false vs)
  | jsp a r => exact OB.bind (read r m) (fun v => jump_blur hB h scry st a true [v])
  | jsf a r n => exact OB.bind (read r m) (fun v => jump_blur hB h scry st a true [v])
  | don r => exact OB.bind (read r m) (fun v => ⟨rfl, rfl⟩)
  | bom x => exact ⟨blur_two h, rfl⟩

/-- What the jump hook gives in two traces. -/
def JB : Option (Option (BOut σ)) → Option (Option (BOut σ)) → Prop
  | none, none => True
  | some none, some none => True
  | some (some x), some (some y) => BB x y
  | _, _ => False

/-- **The hook does not read the content of mean frames** at the block `o`. -/
def Hook.Blur (X : Hook σ) (o : Nat) : Prop :=
  ∀ (st : σ) (m : Regs) (tr tr' : Trace), tr.map blurFrame = tr'.map blurFrame →
    JB (X.jump o st m tr) (X.jump o st m tr')

theorem Hook.Blur.inert {X : Hook σ} {o : Nat} (h : X.Inert o) : X.Blur o := by
  intro st m tr tr' _
  rw [h.2, h.2]
  trivial

/-- **A block does not read the content of mean frames.** -/
theorem stepX_blur {O : Oracle σ} {need : Bell → Option NeedOrd} (hB : OracleBlind O need) (scry : Noun)
    {X : Hook σ} (b : Blob) (rqs : List Req) (j : Jmp) (hX : X.Blur j.there) (st : σ) (m : Regs)
    {tr tr' : Trace} (h : tr.map blurFrame = tr'.map blurFrame) :
    OB (stepX O scry X b rqs st m tr j) (stepX O scry X b rqs st m tr' j) := by
  unfold stepX
  refine OB.bind (evalPass j.args b.par m) (fun regs1 => ?_)
  cases List.foldlM fillReq regs1 rqs with
  | none => exact ⟨blur_two h, rfl⟩
  | some regs2 =>
    unfold restX
    refine OB.bind (X.fill j.there regs2) (fun en => ?_)
    cases en with
    | none => exact ⟨blur_two h, rfl⟩
    | some regs3 =>
      have hr := runOps_blur hB scry b.body st regs3 tr tr' h
      simp only
      cases e1 : runOps O scry st regs3 tr b.body with
      | none =>
        cases e2 : runOps O scry st regs3 tr' b.body with
        | none => trivial
        | some y => rw [e1, e2] at hr; exact hr.elim
      | some x =>
        cases e2 : runOps O scry st regs3 tr' b.body with
        | none => rw [e1, e2] at hr; exact hr.elim
        | some y =>
          rw [e1, e2] at hr
          obtain ⟨t1, m1, tr1, s1⟩ := x
          obtain ⟨t2, m2, tr2, s2⟩ := y
          obtain ⟨hb, em, htr, es⟩ := hr
          simp only at hb em htr es
          subst em; subst es
          simp only [Option.bind_some]
          cases t1 with
          | zero v =>
            rw [blur_zero_inv hb]
            simp only
            have hj := hX s1 m1 tr1 tr2 htr
            cases j1 : X.jump j.there s1 m1 tr1 with
            | none =>
              cases j2 : X.jump j.there s1 m1 tr2 with
              | none => trivial
              | some w' => rw [j1, j2] at hj; exact hj.elim
            | some w =>
              cases j2 : X.jump j.there s1 m1 tr2 with
              | none => rw [j1, j2] at hj; cases w <;> exact hj.elim
              | some w' =>
                rw [j1, j2] at hj
                simp only [Option.bind_some]
                cases w with
                | none =>
                  cases w' with
                  | none => exact finStep_blur hB htr scry b.fin s1 m1
                  | some _ => exact hj.elim
                | some y1 =>
                  cases w' with
                  | none => exact hj.elim
                  | some y2 => exact hj
          | one bb =>
            rw [blur_one_inv hb]
            exact ⟨rfl, rfl⟩
          | two bb =>
            obtain ⟨b', e, hbb⟩ := blur_two_inv hb
            rw [e]
            exact ⟨blur_two hbb, rfl⟩

/-! ## 3. The run in two traces -/

/-- **`runSoft` does not read the content of mean frames**: a result of the code in one trace is a result in a
trace that is the same up to that content, the same up to it. -/
theorem runSoft_blur {O : Oracle σ} {need : Bell → Option NeedOrd} (hB : OracleBlind O need) {scry : Noun}
    {bl : TM Blob} {X : Hook σ} {rq : List Req} (hX : ∀ o, X.Blur o) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl X rq scry st m tr j = some r →
      ∀ tr', tr.map blurFrame = tr'.map blurFrame →
        ∃ r', runSoft O bl X rq scry st m tr' j = some r' ∧ blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 := by
  intro st m tr j r hrun tr' htr
  exact runSoft_sim_le (bl := bl) (bl' := bl) (X := X) (X' := X) (rq := rq) (rq' := rq) (O := O) (scry := scry)
    (fun r r' => blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2)
    (fun p q => p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1.map blurFrame = q.2.2.1.map blurFrame ∧ p.2.2.2 = q.2.2.2)
    (fun st m tr j q r hP hrun => by
      obtain ⟨st', m', tr', j'⟩ := q
      obtain ⟨e1, e2, e3, e4⟩ := hP
      simp only at e1 e2 e3 e4
      subst e1; subst e2; subst e4
      have hex : ∃ b, HoonMap.get bl j.there = some b := by
        cases hb : HoonMap.get bl j.there with
        | none => rw [runSoft_eq, hb] at hrun; cases hrun
        | some b => exact ⟨b, rfl⟩
      obtain ⟨b, hb⟩ := hex
      have hrun' : (stepX O scry X b (rq.filter (·.o == j.there)) st m tr j).bind
          (runCont (runSoft O bl X rq scry)) = some r := by
        rw [runSoft_eq, hb] at hrun; exact hrun
      have hrel := stepX_blur hB scry b (rq.filter (·.o == j.there)) j (hX j.there) st m e3
      cases hx : stepX O scry X b (rq.filter (·.o == j.there)) st m tr j with
      | none => rw [hx] at hrun'; cases hrun'
      | some x =>
        cases hx1 : stepX O scry X b (rq.filter (·.o == j.there)) st m tr' j with
        | none => rw [hx, hx1] at hrel; exact hrel.elim
        | some x1 =>
          rw [hx, hx1] at hrel
          have hr' : runSoft O bl X rq scry st m tr' j = runCont (runSoft O bl X rq scry) x1 := by
            rw [runSoft_eq, hb]
            simp only [Option.bind_some]
            rw [hx1]
            rfl
          refine ⟨b, x, x, x1, hb, hx, Flow.done _, hr', ?_⟩
          cases x with
          | inl r1 =>
            cases x1 with
            | inl r2 => exact hrel
            | inr _ => exact hrel.elim
          | inr p =>
            cases x1 with
            | inl _ => exact hrel.elim
            | inr q => exact hrel)
    st m tr j r hrun (st, m, tr', j) ⟨rfl, rfl, htr, rfl⟩

/-! ## 4. The hooks of a state -/

/-- **The hooks of a state do not read the content of mean frames**, where the oracle does not. -/
theorem softX_blur {O : Oracle σ} {need : Bell → Option NeedOrd} (hB : OracleBlind O need) (scry : Noun)
    (s : GenSf TM) (rq : List Req) (o : Nat) : (softX O scry s rq).Blur o := by
  intro st m tr tr' h
  show JB (match HoonMap.get s.soft o with
      | Option.none => some Option.none
      | some e => softJump O scry s rq o e st m tr)
    (match HoonMap.get s.soft o with
      | Option.none => some Option.none
      | some e => softJump O scry s rq o e st m tr')
  cases HoonMap.get s.soft o with
  | none => trivial
  | some e =>
    simp only
    unfold softJump
    cases takenAt s rq o e m with
    | none => trivial
    | some ts =>
      simp only [Option.bind_some]
      cases cutAll e.sur e.b.less ts with
      | none => trivial
      | some c =>
        simp only [Option.bind_some]
        split
        · trivial
        · cases subjectOf ((c.tries.filter tryFails).map fun t => (t.1, t.2.1)) m e.ned 1 e.b.less with
          | none => trivial
          | some S =>
            simp only [Option.bind_some]
            obtain ⟨h1, h2⟩ := hB.2 st e.b true [S] tr tr' scry h
            by_cases k1 : e.kin = 1
            · simp only [if_pos k1]
              cases c1 : O.call st e.b true [S] tr scry with
              | none =>
                cases c2 : O.call st e.b true [S] tr' scry with
                | none => trivial
                | some r2 => rw [c1, c2] at h2; cases h2
              | some r1 =>
                cases c2 : O.call st e.b true [S] tr' scry with
                | none => rw [c1, c2] at h2; cases h2
                | some r2 =>
                  rw [c1, c2] at h1 h2
                  exact ⟨h1, Option.some.inj h2⟩
            · simp only [if_neg k1]
              by_cases k0 : e.kin = 0
              · simp only [if_pos k0]
                cases c1 : O.call st e.b true [S] tr scry with
                | none =>
                  cases c2 : O.call st e.b true [S] tr' scry with
                  | none => trivial
                  | some r2 => rw [c1, c2] at h2; cases h2
                | some r1 =>
                  cases c2 : O.call st e.b true [S] tr' scry with
                  | none => rw [c1, c2] at h2; cases h2
                  | some r2 =>
                    rw [c1, c2] at h1 h2
                    obtain ⟨t1, s1⟩ := r1
                    obtain ⟨t2, s2⟩ := r2
                    have es : s1 = s2 := Option.some.inj h2
                    subst es
                    have hb : blur (some t1) = blur (some t2) := h1
                    simp only [Option.bind_some]
                    cases t1 with
                    | zero p =>
                      rw [blur_zero_inv hb]
                      exact ⟨rfl, rfl, h, rfl⟩
                    | one b =>
                      rw [blur_one_inv hb]
                      exact ⟨rfl, rfl⟩
                    | two b =>
                      obtain ⟨b', e', hbb⟩ := blur_two_inv hb
                      rw [e']
                      exact ⟨blur_two hbb, rfl⟩
              · simp only [if_neg k0]
                by_cases k2 : e.kin = 2
                · simp only [if_pos k2]
                  exact ⟨rfl, rfl, by simp [h, blurFrame], rfl⟩
                · simp only [if_neg k2]
                  trivial

end Formalization.SkaModel.RunSpec
