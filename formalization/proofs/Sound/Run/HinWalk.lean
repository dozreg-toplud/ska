import proofs.Sound.Run.HinVals

/-! # The walks keep the bracket of the hints

`vl_runLCX` and `vl_runLCS2`: with the targets of the goal safe at the stack `h` (and `h` empty for the goal `%done`),
the target that `+run` hands back is safe at `h`.  The proofs are the induction on the formula.  A case without a hint
op is the walk of its text (`hk_run`), the recursive calls are the induction hypotheses.

A hint case is `vl_bracket`: the epilogue block holds the closing op and hops to the target of the goal, so it is
safe at the stack with the entry of the hint pushed; the body runs toward the epilogue at that longer stack (the
induction hypothesis at another stack: this is why the stack is a variable of the induction); the prologue block
holds the pushing op and hops to the entry of the body, so it is safe at `h` again.  What follows the prologue (the
formula of the clue, compiled toward the prologue) is at `h`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.HK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {G : GP} {h : List Hin}

/-- A block of one op and a hop: safe where the op steps the stack to one at which the target is safe. -/
theorem midG_one {p : Pole} {st st' : List Hin} (par : List Nat) (th : Jmp) (hp : evalPairN p st = some st')
    (ht : G th.there st') : MidG G ⟨par, [p], Termin.hop th⟩ st :=
  ⟨st', by simp only [stepHin, hp, Option.bind_some], (ok2_hop th).2 ht⟩

/-- **The bracket of a hint**, in `CM`: epilogue, body, `+lazy-bound`, prologue. -/
theorem vl_bracket {β : Type} [Hk β] {R : β → Prop} (cl op : Pole) (e : Hin)
    (hcl : evalPairN cl (e :: h) = some h) (hop : evalPairN op h = some (e :: h))
    (th : Jmp) (hth : G th.there h) (laz : Lazy S) (region : List Nat)
    (body : CGoalL S → List Nat → CM Map (NextL S))
    (hb1 : ∀ goal region, Fr G Fresh (Emb G) (body goal region))
    (hb2 : ∀ goal region, Hk.ok2 G (e :: h) goal →
      Val G (e :: h) Fresh (Emb G) (body goal region) (Hk.ok2 G (e :: h)))
    (k : Nat → NextL S → CM Map β)
    (hk1 : ∀ prol nex, Fr G Fresh (Emb G) (k prol nex))
    (hk2 : ∀ prol nex, G prol h → Val G h Fresh (Emb G) (k prol nex) R) :
    Val G h Fresh (Emb G) (emit ⟨[], [cl], Termin.hop th⟩ >>= fun epil =>
      body (CGoalL.next laz (jmp0 epil)) region >>= fun nexFol =>
      lazyBound nexFol region >>= fun nexFol2 =>
      emit ⟨[], [op], Termin.hop nexFol2.th⟩ >>= fun prol => k prol nexFol2) R := by
  have hlb1 : ∀ n : NextL S, Fr G Fresh (Emb G) (lazyBound n region : CM Map (NextL S)) :=
    fun n => fr_lazyBound n trivial region (HkT1.t1 _ _)
  refine Val.bind (fr_emit _) (vl_emit_gen _) (fun epil _ => ?_) (fun epil _ hep => ?_)
  · exact Fr.bind (hb1 _ _) (fun n _ => Fr.bind (hlb1 n) (fun n2 _ => Fr.bind (fr_emit _) (fun prol _ => hk1 prol n2)))
  · have hep' : G epil (e :: h) := hep _ (midG_one _ _ hcl hth)
    refine Val.bind (Q := fun n : NextL S => G n.th.there (e :: h)) (hb1 _ _) (Val.restack (hb2 _ _ hep'))
      (fun n _ => Fr.bind (hlb1 n) (fun n2 _ => Fr.bind (fr_emit _) (fun prol _ => hk1 prol n2)))
      (fun n _ hn => ?_)
    refine Val.bind (Q := fun n : NextL S => G n.th.there (e :: h)) (hlb1 n)
      (Val.restack (vl_lazyBound n trivial hn region (HkT1.t1 _ _) (HkT2.t2 _ _ _)))
      (fun n2 _ => Fr.bind (fr_emit _) (fun prol _ => hk1 prol n2)) (fun n2 _ hn2 => ?_)
    exact Val.bind (fr_emit _) (vl_emit_gen _) (fun prol _ => hk1 prol n2)
      (fun prol _ hpr => hk2 prol n2 (hpr _ (midG_one _ _ hop hn2)))

/-- **The bracket of a hint**, in `CMS`. -/
theorem vlS_bracket {β : Type} [Hk β] {R : β → Prop} (cl op : Pole) (e : Hin)
    (hcl : evalPairN cl (e :: h) = some h) (hop : evalPairN op h = some (e :: h))
    (th : Jmp) (hth : G th.there h) (laz : Lazy S) (region : List Nat)
    (body : CGoalL S → List Nat → CMS Map (NextL S))
    (hb1 : ∀ goal region, Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (body goal region))
    (hb2 : ∀ goal region, Hk.ok2 G (e :: h) goal →
      Val G (e :: h) (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (body goal region)
        (Hk.ok2 G (e :: h)))
    (k : Nat → NextL S → CMS Map β)
    (hk1 : ∀ prol nex, Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (k prol nex))
    (hk2 : ∀ prol nex, G prol h →
      Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (k prol nex) R) :
    Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g)
      (liftS (emit ⟨[], [cl], Termin.hop th⟩) >>= fun epil =>
      body (CGoalL.next laz (jmp0 epil)) region >>= fun nexFol =>
      liftS (lazyBound nexFol region) >>= fun nexFol2 =>
      liftS (emit ⟨[], [op], Termin.hop nexFol2.th⟩) >>= fun prol => k prol nexFol2) R := by
  have hlb1 : ∀ n : NextL S, Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g)
      (liftS (lazyBound n region) : CMS Map (NextL S)) :=
    fun n => fr_liftS (fr_lazyBound n trivial region (HkT1.t1 _ _))
  have hem1 : ∀ b : Blob, Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g)
      (liftS (emit b) : CMS Map Nat) := fun b => fr_liftS (fr_emit b)
  refine Val.bind (hem1 _) (vl_liftS (vl_emit_gen _)) (fun epil _ => ?_) (fun epil _ hep => ?_)
  · exact Fr.bind (hb1 _ _) (fun n _ => Fr.bind (hlb1 n) (fun n2 _ => Fr.bind (hem1 _) (fun prol _ => hk1 prol n2)))
  · have hep' : G epil (e :: h) := hep _ (midG_one _ _ hcl hth)
    refine Val.bind (Q := fun n : NextL S => G n.th.there (e :: h)) (hb1 _ _) (Val.restack (hb2 _ _ hep'))
      (fun n _ => Fr.bind (hlb1 n) (fun n2 _ => Fr.bind (hem1 _) (fun prol _ => hk1 prol n2)))
      (fun n _ hn => ?_)
    refine Val.bind (Q := fun n : NextL S => G n.th.there (e :: h)) (hlb1 n)
      (Val.restack (vl_liftS (vl_lazyBound n trivial hn region (HkT1.t1 _ _) (HkT2.t2 _ _ _))))
      (fun n2 _ => Fr.bind (hem1 _) (fun prol _ => hk1 prol n2)) (fun n2 _ hn2 => ?_)
    exact Val.bind (hem1 _) (vl_liftS (vl_emit_gen _)) (fun prol _ => hk1 prol n2)
      (fun prol _ hpr => hk2 prol n2 (hpr _ (midG_one _ _ hop hn2)))

/-! ## The ops of the hints step the stack -/

theorem close_s (tag : Nat) (body : Noun) (st : List Hin) :
    evalPairN (Pole.hse tag body) ((Hin.s, tag) :: st) = some st := by
  simp [evalPairN, closeHin]

theorem close_d (tag toke : Nat) (body : Noun) (st : List Hin) :
    evalPairN (Pole.hde tag toke body) ((Hin.d, tag) :: st) = some st := by
  simp [evalPairN, closeHin]

theorem close_t (st : List Hin) : evalPairN Pole.hte ((Hin.t, 0) :: st) = some st := by
  simp [evalPairN, closeHin]

set_option maxHeartbeats 3200000 in
/-- **The walk without soft calls keeps the bracket**, over a call law that does. -/
theorem vl_runLCX [HoonMapKeys Map] (env : CallEnv)
    (call : (CGoalL S → List Nat → CM Map (NextL S)) → (CGoalL S → List Nat → CM Map (NextL S)) → Nomm → Nomm →
      Option (Bell × Option Noun × SiteK) → CGoalL S → List Nat → CM Map (NextL S))
    (hc1 : Hk.ok1 G call) (hc2 : ∀ st : List Hin, Hk.ok2 G st call) :
    ∀ (nm : Nomm) (h : List Hin) (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (goal : CGoalL S)
      (region : List Nat), Hk.ok2 G h goal →
      Val G h Fresh (Emb G) (runLCX env call hint nm goal region) (Hk.ok2 G h) := by
  intro nm
  induction nm with
  | n11s tag q body ih =>
    intro h hint goal region hg
    rcases hint with _ | ⟨snd, mono⟩
    · simp only [runLCX]; exact Val.none
    · simp only [runLCX]
      split
      · exact ih _ _ _ _ hg
      · hk_step
        hk_step
        refine vl_bracket _ _ (Hin.s, tag) (close_s _ _ _) rfl _ (by assumption) _ _
          (runLCX env call (some (snd, mono)) q) ?_ ?_ _ ?_ ?_
        · intro g r; hk_run
        · intro g r hg'; exact ih _ _ g r hg'
        · intro prol nex; hk_run
        · intro prol nex hp; hk_run
  | n11d tag t q body iht ihq =>
    intro h hint goal region hg
    rcases hint with _ | ⟨snd, mono⟩
    · simp only [runLCX]; exact Val.none
    · simp only [runLCX]
      split
      · hk_run
      · hk_step
        hk_step
        hk_step
        rcases ht : traceTag? tag with _ | tt <;> simp only [ht]
        · refine vl_bracket _ _ (Hin.d, tag) (close_d _ _ _ _) rfl _ (by assumption) _ _
            (runLCX env call (some (snd, mono)) q) ?_ ?_ _ ?_ ?_
          · intro g r; hk_run
          · intro g r hg'; exact ihq _ _ g r hg'
          · intro prol nex; hk_run
          · intro prol nex hp; hk_run
        · refine vl_bracket _ _ (Hin.t, 0) (close_t _) rfl _ (by assumption) _ _
            (runLCX env call (some (snd, mono)) q) ?_ ?_ _ ?_ ?_
          · intro g r; hk_run
          · intro g r hg'; exact ihq _ _ g r hg'
          · intro prol nex; hk_run
          · intro prol nex hp; hk_run
  | mean p b q body k ihp ihq =>
    intro h hint goal region hg
    rcases hint with _ | ⟨snd, mono⟩
    · simp only [runLCX]; exact Val.none
    · simp only [runLCX]
      split
      · split
        · hk_step
          hk_step
          hk_step
          refine vl_bracket _ _ (Hin.t, 0) (close_t _) rfl _ (by assumption) _ _
            (runLCX env call (some (snd, mono)) q) ?_ ?_ _ ?_ ?_
          · intro g r; hk_run
          · intro g r hg'; exact ihq _ _ g r hg'
          · intro prol nex; hk_run
          · intro prol nex hp; hk_run
        · exact Val.none
      · hk_step
        hk_step
        hk_step
        refine vl_bracket _ _ (Hin.t, 0) (close_t _) rfl _ (by assumption) _ _
          (runLCX env call (some (snd, mono)) q) ?_ ?_ _ ?_ ?_
        · intro g r; hk_run
        · intro g r hg'; exact ihq _ _ g r hg'
        · intro prol nex; hk_run
        · intro prol nex hp; hk_run
  | _ =>
    intro h hint goal region hg
    first
    | (simp only [runLCX]; hk_run)
    | (rcases hint with _ | ⟨snd, mono⟩ <;> simp only [runLCX] <;> hk_run)

theorem vl_runLC [HoonMapKeys Map] (env : CallEnv) (nm : Nomm) (goal : CGoalL S) (region : List Nat)
    (hg : Hk.ok2 G h goal) :
    Val G h Fresh (Emb G) (runLC env nm goal region : CM Map (NextL S)) (Hk.ok2 G h) :=
  vl_runLCX env (callL env) (fr_callL env trivial) (fun st => vl_callL env trivial trivial) nm h Option.none goal
    region hg

/-- **The walk with `mono` `&` keeps the bracket.** -/
theorem vl_runLCHR [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) (nm : Nomm)
    (goal : CGoalL S) (region : List Nat) (hg : Hk.ok2 G h goal) :
    Val G h Fresh (Emb G) (runLCHR env snd mono nm goal region : CM Map (NextL S)) (Hk.ok2 G h) :=
  vl_runLCX env (callLMR env mono) (fr_callLMR env trivial mono trivial)
    (fun st => vl_callLMR env trivial trivial mono trivial trivial) nm h (some (snd, mono)) goal region hg

/-- The prologue of a `%mean`: `%hcp` with a constant clue, `%hmp` otherwise; either pushes a trace frame. -/
theorem open_mean (konst : Option Noun) (b : Bell) (subV : List Nat) (body : Noun) (st : List Hin) :
    evalPairN (match konst with | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body) st =
      some ((Hin.t, 0) :: st) := by
  cases konst <;> rfl

set_option maxHeartbeats 3200000 in
/-- **The soft walk keeps the bracket.** -/
theorem vl_runLCS2 [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (h : List Hin) (goal : CGoalL S) (region : List Nat), Hk.ok2 G h goal →
      Val G h (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (runLCS2 env snd nm goal region)
        (Hk.ok2 G h) := by
  intro nm
  induction nm with
  | n11s tag q body ih =>
    intro h goal region hg
    simp only [runLCS2]
    split
    · exact ih _ _ _ hg
    · hk_step
      hk_step
      refine vlS_bracket _ _ (Hin.s, tag) (close_s _ _ _) rfl _ (by assumption) _ _
        (runLCS2 env snd q) ?_ ?_ _ ?_ ?_
      · intro g r; hk_run
      · intro g r hg'; exact ih _ g r hg'
      · intro prol nex; hk_run
      · intro prol nex hp; hk_run
  | n11d tag t q body iht ihq =>
    intro h goal region hg
    simp only [runLCS2]
    split
    · hk_run
    · hk_step
      hk_step
      hk_step
      rcases ht : traceTag? tag with _ | tt <;> simp only [ht]
      · refine vlS_bracket _ _ (Hin.d, tag) (close_d _ _ _ _) rfl _ (by assumption) _ _
          (runLCS2 env snd q) ?_ ?_ _ ?_ ?_
        · intro g r; hk_run
        · intro g r hg'; exact ihq _ g r hg'
        · intro prol nex; hk_run
        · intro prol nex hp; hk_run
      · refine vlS_bracket _ _ (Hin.t, 0) (close_t _) rfl _ (by assumption) _ _
          (runLCS2 env snd q) ?_ ?_ _ ?_ ?_
        · intro g r; hk_run
        · intro g r hg'; exact ihq _ g r hg'
        · intro prol nex; hk_run
        · intro prol nex hp; hk_run
  | mean p b q body k ihp ihq =>
    intro h goal region hg
    simp only [runLCS2]
    split
    · exact Val.none
    · hk_step
      hk_step
      hk_step
      refine vlS_bracket _ _ (Hin.t, 0) (close_t _) (open_mean _ _ _ _ _) _ (by assumption) _ _
        (runLCS2 env snd q) ?_ ?_ _ ?_ ?_
      · intro g r; hk_run
      · intro g r hg'; exact ihq _ g r hg'
      · intro prol nex; hk_run
      · intro prol nex hp; hk_run
  | _ =>
    intro h goal region hg
    simp only [runLCS2]
    hk_run

end Formalization.SkaModel.HK
