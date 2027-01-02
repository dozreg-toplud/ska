import proofs.Sound.Run.RetsEmitPrim

/-! # The definitions of the walk keep the clause of products in parts

One lemma per definition in the closure of the walk, in the order of dependency (the list and the text of
`proofs/Sound/Run/BellsDefs.lean`).  The definitions that write an end of a function (`%don`, `%dox`, a tail call) or a
call that awaits `%rtl` ops have a premise: the shape they are handed is the shape of the function, or the shape of
the callee. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RW

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {P : Par}

/-- `+spin-split` with a gate that keeps the invariant. -/
theorem ok_spinSplit {σ α β γ : Type} [Ok β] [Ok γ] {I : σ → Prop} {f : α → StateT σ Option (β × γ)}
    (hf : ∀ a, Keeps P I (f a)) {l : List α} : Keeps P I (Lazy.spinSplit f l) := by
  induction l with
  | nil => unfold Lazy.spinSplit; rw_run
  | cons a rest ih => unfold Lazy.spinSplit; rw_run

theorem ok_copyNeed : Ok.ok P (@Comp.copyNeed Map) := by rw_rec Comp.copyNeed

theorem ok_mergeEnt : Ok.ok P (@Comp.Lazy.mergeEnt S _ Map _) := by rw_def Comp.Lazy.mergeEnt

theorem ok_mergeEnts : Ok.ok P (@Comp.Lazy.mergeEnts S _ Map _) := by rw_rec Comp.Lazy.mergeEnts

theorem ok_copyLazyL : Ok.ok P (@Comp.Lazy.copyLazyL S _ Map _) := by rw_def Comp.Lazy.copyLazyL

theorem ok_must : Ok.ok P (@Comp.must Map) := by rw_def Comp.must

theorem ok_mustAt : Ok.ok P (@Comp.mustAt Map _) := by rw_def Comp.mustAt

theorem ok_intoLoop : Ok.ok P (@Comp.intoLoop Map _) := by rw_rec Comp.intoLoop

theorem ok_intoNeed : Ok.ok P (@Comp.intoNeed Map _) := by rw_def Comp.intoNeed

/-- A raw step: the looks are parted purely, the need by `intoNeed`. -/
theorem ok_intoSure : Ok.ok P (@Comp.intoSure S _ Map _) := fun axe _ sur _ o _ => ⟨fun g a g' e hi => by
  unfold intoSure at e
  cases h1 : intoLok axe sur.lok with
  | none => rw [h1] at e; exact nomatch e
  | some p =>
    obtain ⟨ld, lr⟩ := p
    rw [h1] at e
    dsimp only [Option.bind] at e
    cases h2 : intoNeed axe sur.ned o g with
    | none => rw [h2] at e; exact nomatch e
    | some q =>
      obtain ⟨⟨nd, nr⟩, g1⟩ := q
      rw [h2] at e; cases e
      exact ⟨((ok_intoNeed axe trivial sur.ned trivial o trivial).keep g _ _ h2 hi).1, OkTriv.triv _ _⟩⟩

theorem ok_intoEnt : Ok.ok P (@Comp.Lazy.intoEnt S _ Map _) := by rw_def Comp.Lazy.intoEnt

theorem ok_intoLoopL : Ok.ok P (@Comp.Lazy.intoLoopL S _ Map _) := by rw_def Comp.Lazy.intoLoopL

theorem ok_splitNeed : Ok.ok P (@Comp.splitNeed Map _) := by rw_def Comp.splitNeed

/-- A raw step: the looks are split purely, the need by `splitNeed`. -/
theorem ok_splitSure : Ok.ok P (@Comp.splitSure S _ Map _) := fun sur _ o _ => ⟨fun g a g' e hi => by
  unfold splitSure at e
  cases h1 : splitLok sur.lok with
  | none => rw [h1] at e; exact nomatch e
  | some p =>
    obtain ⟨lh, lt⟩ := p
    rw [h1] at e
    dsimp only [Option.bind] at e
    cases h2 : splitNeed sur.ned o g with
    | none => rw [h2] at e; exact nomatch e
    | some q =>
      obtain ⟨⟨nh, nt⟩, g1⟩ := q
      rw [h2] at e; cases e
      exact ⟨((ok_splitNeed sur.ned trivial o trivial).keep g _ _ h2 hi).1, OkTriv.triv _ _⟩⟩

theorem ok_splitEnt : Ok.ok P (@Comp.Lazy.splitEnt S _ Map _) := by rw_def Comp.Lazy.splitEnt

theorem ok_splitLoop : Ok.ok P (@Comp.Lazy.splitLoop S _ Map _) := by rw_def Comp.Lazy.splitLoop

theorem ok_walkEnts : Ok.ok P (@Comp.Lazy.walkEnts S Map) := by rw_rec Comp.Lazy.walkEnts

theorem ok_walkLazy : Ok.ok P (@Comp.Lazy.walkLazy S Map) := by rw_def Comp.Lazy.walkLazy

theorem ok_bombL : Ok.ok P (@Comp.bombL S _ Map _) := by rw_def Comp.bombL

/-- At `%done` it makes a `%don`. -/
theorem ok_simpleNextL {goal : CGoalL S} (h : goal = CGoalL.done → P.s = Rets.one) :
    Keeps P (InvG P) (Comp.simpleNextL goal : CM Map (NextL S)) := by
  unfold Comp.simpleNextL
  rw_run

theorem ok_lookPath : Ok.ok P (@Comp.lookPath Map) := by rw_rec Comp.lookPath

theorem ok_sureRequireLook : Ok.ok P (@Comp.sureRequireLook S _ Map) := by rw_def Comp.sureRequireLook

theorem ok_kernBoth : Ok.ok P (@Comp.kernBoth Map) := by rw_def Comp.kernBoth

theorem ok_kernLoop : Ok.ok P (@Comp.kernLoop Map) := by rw_rec Comp.kernLoop

theorem ok_kernNeed : Ok.ok P (@Comp.kernNeed Map) := by rw_def Comp.kernNeed

theorem ok_kernGate : Ok.ok P (@Comp.kernGate S _ Map _) := by rw_def Comp.kernGate

theorem ok_kern : Ok.ok P (@Comp.kern S _ Map _) := by rw_def Comp.kern

theorem ok_kerf : Ok.ok P (@Comp.kerf S _ Map _) := by rw_def Comp.kerf

theorem ok_copyL : Ok.ok P (@Comp.copyL S _ Map _) := by rw_def Comp.copyL

theorem ok_pastL : Ok.ok P (@Comp.pastL S _ Map _) := by rw_def Comp.pastL

theorem ok_needOrdAllocRegs : Ok.ok P (@Comp.needOrdAllocRegs Map) := by rw_rec Comp.needOrdAllocRegs

/-- The walk of the text; the raw step in it moves an entry of `soft` and leaves the `Gen` part. -/
theorem ok_softBond : Ok.ok P (@Comp.softBond S _ Map _) := by
  rw_def Comp.softBond
  exact ok_softMove _ _ _ _

theorem ok_softLookA : Ok.ok P (@Comp.softLookA S _ Map) := by rw_def Comp.softLookA

theorem ok_kernGateS : Ok.ok P (@Comp.kernGateS S _ Map _) := by rw_def Comp.kernGateS

theorem ok_walkEntsS : Ok.ok P (@Comp.walkEntsS S Map) := by rw_rec Comp.walkEntsS

theorem ok_walkLazyS : Ok.ok P (@Comp.walkLazyS S Map) := by rw_def Comp.walkLazyS

theorem ok_kernS : Ok.ok P (@Comp.kernS S _ Map _) := by rw_def Comp.kernS

theorem ok_kerfS : Ok.ok P (@Comp.kerfS S _ Map _) := by rw_def Comp.kerfS

theorem ok_mergeEntS : Ok.ok P (@Comp.mergeEntS S _ Map _) := by rw_def Comp.mergeEntS

theorem ok_mergeEntsS : Ok.ok P (@Comp.mergeEntsS S _ Map _) := by rw_rec Comp.mergeEntsS

theorem ok_copyLazyLS : Ok.ok P (@Comp.copyLazyLS S _ Map _) := by rw_def Comp.copyLazyLS

theorem ok_copyLS : Ok.ok P (@Comp.copyLS S _ Map _) := by rw_def Comp.copyLS

/-! ## Products in parts (`proofs/Model/Ska/CompRets.lean`) -/

theorem ok_retsNeed : Ok.ok P (@Comp.retsNeed Map) := by rw_rec Comp.retsNeed

theorem ok_regsN : Ok.ok P (@Comp.regsN Map) := by rw_rec Comp.regsN

theorem ok_retsRegs : Ok.ok P (@Comp.retsRegs Map) := by rw_def Comp.retsRegs

theorem bind_retsRegs {β : Type} [Ok β] {ret : Rets} {k : List Nat → CM Map β}
    (h : ∀ v, True → v.length = ret.size → Keeps P (InvG P) (k v)) : Keeps P (InvG P) (Comp.retsRegs ret >>= k) :=
  Keeps.bindV (ok_retsRegs _ trivial) (val_regsN _) (fun v _ hv => h v trivial hv)

theorem bind_retsNeed {β : Type} [Ok β] {ret : Rets} {k : Need → CM Map β}
    (h : ∀ n, True → (flattenNeed n).length = ret.size → Keeps P (InvG P) (k n)) :
    Keeps P (InvG P) (Comp.retsNeed ret >>= k) :=
  Keeps.bindV (ok_retsNeed _ trivial) (val_retsNeed _) (fun v _ hv => h v trivial hv)

theorem bind_liftO {α β : Type} [Ok α] [Ok β] {x : Option α} {k : α → CM Map β} (hx : Ok.ok P x)
    (h : ∀ a, Ok.ok P a → x = some a → Keeps P (InvG P) (k a)) : Keeps P (InvG P) (liftO x >>= k) :=
  Keeps.bindV (ok_liftO hx) (val_liftO x) h

theorem bind_liftS_liftO {α β : Type} [Ok α] [Ok β] {x : Option α} {k : α → CMS Map β} (hx : Ok.ok P x)
    (h : ∀ a, Ok.ok P a → x = some a → Keeps P (InvS P) (k a)) : Keeps P (InvS P) (liftS (liftO x) >>= k) :=
  Keeps.bindV (ok_liftS (ok_liftO hx)) (Val.liftS (val_liftO x)) h

/-- `+done-next` of the shape of the function: `%don` at `~`, `%dox` with the registers of the shape at a pair. -/
theorem ok_doneNext {mine : Rets} (h : mine = P.s) : Keeps P (InvG P) (Comp.doneNext mine : CM Map (NextL S)) := by
  cases mine with
  | one =>
    exact Keeps.bind ok_re fun _ _ => Keeps.bind (ok_emit _ ⟨(finOK_don _).mpr h.symm, rfl⟩) fun _ _ =>
      Keeps.pure (OkTriv.triv _ _)
  | pair p q =>
    unfold Comp.doneNext
    refine bind_retsNeed fun n _ hn => ?_
    dsimp only
    split
    · exact Keeps.none
    · refine Keeps.bind (ok_emit _ ⟨(finOK_dox _ _).mpr ⟨h, hn⟩, rfl⟩) fun _ _ => Keeps.pure (OkTriv.triv _ _)

theorem ok_simpleNextM {mine : Rets} (h : mine = P.s) {goal : CGoalL S} :
    Keeps P (InvG P) (Comp.simpleNextM mine goal : CM Map (NextL S)) := by
  unfold Comp.simpleNextM
  split
  · exact ok_simpleNextL fun _ => h.symm
  · split
    · exact ok_doneNext h
    · rename_i hg; exact ok_simpleNextL fun e => (hg e).elim

theorem ok_lest : Ok.ok P (@Comp.lest Map) := by rw_def Comp.lest

theorem bind_lest {β : Type} [Ok β] {l : List Nat} {k : Nat × List Nat → CM Map β}
    (h : ∀ x, True → l = x.1 :: x.2 → Keeps P (InvG P) (k x)) : Keeps P (InvG P) (Comp.lest l >>= k) :=
  Keeps.bindV (ok_lest _ (OkTriv.triv _ _)) (val_lest l) (fun v _ hv => h v trivial hv)

theorem bind_liftS_lest {β : Type} [Ok β] {l : List Nat} {k : Nat × List Nat → CMS Map β}
    (h : ∀ x, True → l = x.1 :: x.2 → Keeps P (InvS P) (k x)) : Keeps P (InvS P) (liftS (Comp.lest l) >>= k) :=
  Keeps.bindV (ok_liftS (ok_lest _ (OkTriv.triv _ _))) (Val.liftS (val_lest l)) (fun v _ hv => h v trivial hv)

theorem ok_wholeOf : Ok.ok P (@Comp.wholeOf Map) := by rw_rec Comp.wholeOf

theorem ok_conv : Ok.ok P (@Comp.conv Map) := by rw_rec Comp.conv

/-- `+soft-back` of the shape of the function: `%jsp` / `%jsf` at `~`, `%dox` with the registers of the shape at a
pair.  The ops in front are plain. -/
theorem ok_softBack {mine : Rets} (h : mine = P.s) {kon : List Pole} (hk : Ok.ok P kon) {b : Bell}
    {rin : Option Ring} {rub : Nat} : Keeps P (InvG P) (Comp.softBack mine kon b rin rub : CM Map Nat) := by
  cases mine with
  | one =>
    unfold Comp.softBack
    refine ok_emit _ ⟨?_, (bodyOK_plain hk).mpr trivial⟩
    cases rin with
    | none => exact (finOK_jsp _ _).mpr h.symm
    | some u => exact (finOK_jsf _ _ _).mpr h.symm
  | pair p q =>
    unfold Comp.softBack
    refine Keeps.bind ok_re fun w _ => bind_retsRegs fun v _ hv => Keeps.bind (ok_lest _ (OkTriv.triv _ _)) fun _ _ =>
      Keeps.bind (ok_conv _ trivial _ trivial _ (OkTriv.triv _ _)) fun ops hops =>
      ok_emit _ ⟨(finOK_dox _ _).mpr ⟨h, hv⟩, (bodyOK_plain ?_).mpr trivial⟩
    refine (ok_append _ _).2 ⟨(ok_append _ _).2 ⟨hk, (ok_cons _ _).2 ⟨?_, fun _ hx => nomatch hx⟩⟩, hops⟩
    cases rin <;> exact rfl

/-- The ops of `movsOf` are `%mov`. -/
theorem ok_movsOf (a b : List Nat) : Ok.ok P (Comp.movsOf a b) := by
  induction a generalizing b with
  | nil => intro l h; rw [Comp.movsOf] at h; cases h; intro x hx; cases hx
  | cons a as ih =>
    cases b with
    | nil => intro l h; rw [Comp.movsOf] at h; cases h
    | cons b bs =>
      intro l h
      rw [Comp.movsOf, Option.map_eq_some_iff] at h
      obtain ⟨l', hl', rfl⟩ := h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact rfl
      · exact ih bs l' hl' x hx

/-- The entry of a call with a memo key holds the shape `~`. -/
theorem ok_keyBlockS {env : CallEnv} (hm : env.mine = P.s) {sof : Bool} {b : Bell} {k : Noun} {subNed : Need}
    {goal : CGoalL S} : Keeps P (InvS P) (Comp.keyBlockS env sof b k subNed goal : CMS Map Nat) := by
  unfold Comp.keyBlockS
  rw_run

theorem ok_crashNeed : Ok.ok P (@Comp.crashNeed Map _) := by rw_def Comp.crashNeed

theorem ok_collapseGate : Ok.ok P (@Comp.collapseGate S _ Map _) := by rw_def Comp.collapseGate

theorem ok_crashNeedS : Ok.ok P (@Comp.crashNeedS Map _) := by rw_def Comp.crashNeedS

theorem ok_collapseGateS : Ok.ok P (@Comp.collapseGateS S _ Map _) := by rw_def Comp.collapseGateS

theorem ok_collapseHead : Ok.ok P (@Comp.collapseHead Map _) := by rw_def Comp.collapseHead

theorem ok_collapseLazyAtomL : Ok.ok P (@Comp.collapseLazyAtomL S _ Map _) := by rw_def Comp.collapseLazyAtomL

theorem ok_collapseLazyAtomLS : Ok.ok P (@Comp.collapseLazyAtomLS S _ Map _) := by rw_def Comp.collapseLazyAtomLS

/-- The two blocks return one noun. -/
theorem ok_doneBlocks (h : P.s = Rets.one) : Keeps P (InvG P) (Comp.doneBlocks : CM Map (Nat × Nat)) := by
  unfold Comp.doneBlocks
  rw_run <;> exact ⟨(finOK_don _).mpr h, rfl⟩

theorem ok_forkNeedGo : Ok.ok P (@Comp.forkNeedGo Map) := by rw_rec Comp.forkNeedGo

theorem ok_forkNeed : Ok.ok P (@Comp.forkNeed Map _) := by rw_def Comp.forkNeed

theorem ok_forkSure : Ok.ok P (@Comp.forkSure S Map _) := by rw_def Comp.forkSure

theorem ok_forl : Ok.ok P (@Comp.forl Map _) := by rw_def Comp.forl

theorem ok_softMake : Ok.ok P (@Comp.softMake S _ Map _) := by rw_def Comp.softMake

theorem ok_softIntoLoop : Ok.ok P (@Comp.softIntoLoop S _ Map _) := by rw_rec Comp.softIntoLoop

theorem ok_softInto : Ok.ok P (@Comp.softInto S _ Map _) := by rw_def Comp.softInto

theorem ok_intoEntS : Ok.ok P (@Comp.intoEntS S _ Map _) := by rw_def Comp.intoEntS

theorem ok_intoL : Ok.ok P (@Comp.intoL S _ Map _) := by rw_def Comp.intoL

theorem ok_intoLoopLS : Ok.ok P (@Comp.intoLoopLS S _ Map _) := by rw_def Comp.intoLoopLS

theorem ok_intoLS : Ok.ok P (@Comp.intoLS S _ Map _) := by rw_def Comp.intoLS

theorem ok_lazyBound : Ok.ok P (@Comp.lazyBound S _ Map _) := by rw_def Comp.lazyBound

theorem ok_softOkEnt : Ok.ok P (@Comp.softOkEnt S _ Map _) := by rw_def Comp.softOkEnt

theorem ok_lazySoftOk : Ok.ok P (@Comp.lazySoftOk S _ Map _) := by rw_rec Comp.lazySoftOk

theorem ok_meetMoves : Ok.ok P (@Comp.meetMoves Map _) := by rw_rec Comp.meetMoves

/-- `+meet`, `+whole-into`, `+meet-lax`: one recursion of three functions, by its measure. -/
theorem ok_meet_aux (n : Nat) :
    (∀ o l t, 3 * l.lsize + 2 ≤ n → Keeps P (InvG (Map := Map) P) (meet o l t)) ∧
    (∀ o l d, 3 * l.lsize + 1 ≤ n → Keeps P (InvG (Map := Map) P) (wholeInto o l d)) ∧
    (∀ o g r h tt t, 3 * (Need.lax g r h tt).lsize ≤ n →
      Keeps P (InvG (Map := Map) P) (meetLax o g r h tt t)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have hM : ∀ o l t, 3 * l.lsize + 2 < n → Keeps P (InvG (Map := Map) P) (meet o l t) :=
      fun o l t h => (ih _ h).1 o l t (Nat.le_refl _)
    have hW : ∀ o l d, 3 * l.lsize + 1 < n → Keeps P (InvG (Map := Map) P) (wholeInto o l d) :=
      fun o l d h => (ih _ h).2.1 o l d (Nat.le_refl _)
    have hL : ∀ o g r h tt t, 3 * (Need.lax g r h tt).lsize < n →
        Keeps P (InvG (Map := Map) P) (meetLax o g r h tt t) :=
      fun o g r h tt t hn => (ih _ hn).2.2 o g r h tt t (Nat.le_refl _)
    clear ih
    refine ⟨fun o l t hn => ?_, fun o l d hn => ?_, fun o g r h tt t hn => ?_⟩
    · unfold meet; rw_run
      all_goals (simp only [Need.lsize] at *; omega)
    · unfold wholeInto; rw_run
      all_goals (simp only [Need.lsize] at *; omega)
    · unfold meetLax; rw_run
      all_goals (simp only [Need.lsize] at *; omega)

theorem ok_meet : Ok.ok P (@Comp.meet Map _) := fun o _ l _ t _ => (ok_meet_aux _).1 o l t (Nat.le_refl _)

theorem ok_lerfGate : Ok.ok P (@Comp.lerfGate S _ Map _) := by rw_def Comp.lerfGate

theorem ok_lerf : Ok.ok P (@Comp.lerf S _ Map _) := by rw_def Comp.lerf

theorem ok_lerfGateS : Ok.ok P (@Comp.lerfGateS S _ Map _) := by rw_def Comp.lerfGateS

theorem ok_lerfS : Ok.ok P (@Comp.lerfS S _ Map _) := by rw_def Comp.lerfS

theorem ok_medeLoop : Ok.ok P (@Comp.medeLoop Map _) := by rw_rec Comp.medeLoop

theorem ok_medeGate : Ok.ok P (@Comp.medeGate S _ Map _) := by rw_def Comp.medeGate

theorem ok_medeLoopS : Ok.ok P (@Comp.medeLoopS Map _) := by rw_rec Comp.medeLoopS

theorem ok_medeGateS : Ok.ok P (@Comp.medeGateS S _ Map _) := by rw_def Comp.medeGateS

theorem ok_medeL : Ok.ok P (@Comp.medeL S _ Map _) := by rw_def Comp.medeL

theorem ok_medeLS : Ok.ok P (@Comp.medeLS S _ Map _) := by rw_def Comp.medeLS

theorem ok_pastIfL : Ok.ok P (@Comp.pastIfL S _ Map _) := by rw_def Comp.pastIfL

/-- A raw step: three blocks are read, then the `rep`s and the three `jab`s run. -/
theorem ok_sectThread [HoonMapKeys Map] : Ok.ok P (@Comp.sectThread Map _ _) :=
  fun rid _ o0end _ o1end _ condBefore _ condBetween _ => Keeps.of_point fun g => by
    unfold sectThread
    dsimp only
    cases h0 : HoonMap.get g.blocks o0end with
    | none => exact ⟨fun _ => Option.none, Keeps.none, rfl⟩
    | some b0 =>
      cases h1 : HoonMap.get g.blocks o1end with
      | none => exact ⟨fun _ => Option.none, Keeps.none, rfl⟩
      | some b1 =>
        dsimp only [Option.bind]
        split
        · split
          · exact ⟨fun _ => Option.none, Keeps.none, rfl⟩
          · cases h2 : HoonMap.get g.blocks _ with
            | none => exact ⟨fun _ => Option.none, Keeps.none, rfl⟩
            | some bt =>
              dsimp only [Option.bind]
              refine ⟨_, ?_, rfl⟩
              rw_run
        · exact ⟨fun _ => Option.none, Keeps.none, rfl⟩

theorem ok_sect [HoonMapKeys Map] : Ok.ok P (@Comp.sect S _ Map _ _) := by rw_def Comp.sect

theorem ok_sixNextSimpleC [HoonMapKeys Map] : Ok.ok P (@Comp.sixNextSimpleC S _ Map _ _) := by rw_def Comp.sixNextSimpleC

theorem ok_sixNextLC [HoonMapKeys Map] : Ok.ok P (@Comp.sixNextLC S _ Map _ _) := by rw_def Comp.sixNextLC

theorem ok_splitL : Ok.ok P (@Comp.splitL S _ Map _) := by rw_def Comp.splitL

/-- What is left of the walk of a case at `%done`: the shape that the case read is the shape of the function. -/
macro "rw_mine" h:ident : tactic => `(tactic| first
  | exact ($h).symm.trans ‹_›
  | exact (Eq.symm ‹_›).trans $h
  | exact (finOK_don _).mpr (($h).symm.trans ‹_›)
  | exact ⟨(finOK_don _).mpr (($h).symm.trans ‹_›), rfl⟩)

set_option maxHeartbeats 3200000 in
/-- The walk with no soft calls, at a hint that gives the shape of the function, by the induction on the formula.
The hint cases read the first argument, so it is taken apart there. -/
theorem ok_runLCX [HoonMapKeys Map] {env : CallEnv}
    {call : (CGoalL S → List Nat → CM Map (NextL S)) → (CGoalL S → List Nat → CM Map (NextL S)) → Nomm → Nomm →
      Option (Bell × Option Noun × SiteK) → CGoalL S → List Nat → CM Map (NextL S)}
    {hint : Option ((Nomm → NeedOrd → Bool) × Bool)} (hh : hintMine env hint = P.s) (hcall : Ok.ok P call)
    (nm : Nomm) (goal : CGoalL S) (region : List Nat) :
    Keeps P (InvG P) (Comp.runLCX env call hint nm goal region) := by
  induction nm generalizing goal region <;>
    first
    | (simp only [runLCX]; rw_run <;> rw_mine hh; done)
    | (rcases hint with _ | ⟨snd, mono⟩ <;> simp only [runLCX] <;> rw_run <;> rw_mine hh)

/-- The walk with no soft calls at `[%1]`, where the soft walk runs it: at `%done` it returns one noun. -/
theorem ok_runLC_n1 [HoonMapKeys Map] {env : CallEnv} {k : Noun} {goal : CGoalL S} {region : List Nat}
    (h : goal = CGoalL.done → P.s = Rets.one) :
    Keeps P (InvG P) (Comp.runLC env (Nomm.n1 k) goal region : CM Map (NextL S)) := by
  unfold Comp.runLC Comp.runLCG
  simp only [runLCX, hintMine]
  rw_run

theorem ok_softFromEnt : Ok.ok P (@Comp.softFromEnt S _ Map _) := by rw_def Comp.softFromEnt

theorem ok_softFromEnts : Ok.ok P (@Comp.softFromEnts S _ Map _) := by rw_rec Comp.softFromEnts

/-- A raw step: the state is read, then `softFromEnts` runs. -/
theorem ok_softFrom : Ok.ok P (@Comp.softFrom S _ Map _) := fun axe _ laz _ => ⟨fun s a s' e hi => by
  unfold softFrom at e
  split at e
  · cases e; exact ⟨hi, trivial⟩
  · split at e
    · cases e; exact ⟨hi, trivial⟩
    · exact (Keeps.map (ok_softFromEnts axe trivial laz.ents (OkTriv.triv _ _)) (fun _ _ => trivial)).keep s a s' e hi⟩

theorem ok_sixNextSimpleCS [HoonMapKeys Map] : Ok.ok P (@Comp.sixNextSimpleCS S _ Map _ _) := by rw_def Comp.sixNextSimpleCS

theorem ok_sixNextLCS [HoonMapKeys Map] : Ok.ok P (@Comp.sixNextLCS S _ Map _ _) := by rw_def Comp.sixNextLCS

theorem ok_softSplit : Ok.ok P (@Comp.softSplit S _ Map _) := by rw_def Comp.softSplit

theorem ok_splitEntS : Ok.ok P (@Comp.splitEntS S _ Map _) := by rw_def Comp.splitEntS

theorem ok_splitLoopS : Ok.ok P (@Comp.splitLoopS S _ Map _) := by rw_def Comp.splitLoopS

theorem ok_splitLS : Ok.ok P (@Comp.splitLS S _ Map _) := by rw_def Comp.splitLS

theorem ok_spread : Ok.ok P (@Comp.spread S _ Map _) := by rw_rec Comp.spread

theorem ok_spreadS : Ok.ok P (@Comp.spreadS S _ Map _) := by rw_rec Comp.spreadS

theorem bind_spread {β : Type} [Ok β] {nex : NextL S} {ret : Rets} {k : List Nat × Nat → CM Map β}
    (h : ∀ x, True → x.1.length = ret.size → Keeps P (InvG P) (k x)) : Keeps P (InvG P) (Comp.spread nex ret >>= k) :=
  Keeps.bindV (ok_spread _ (OkTriv.triv _ _) _ trivial) (val_spread _ _) (fun v _ hv => h v trivial hv)

theorem bind_spreadS {β : Type} [Ok β] {nex : NextL S} {ret : Rets} {k : List Nat × Nat → CMS Map β}
    (h : ∀ x, True → x.1.length = ret.size → Keeps P (InvS P) (k x)) : Keeps P (InvS P) (Comp.spreadS nex ret >>= k) :=
  Keeps.bindV (ok_spreadS _ (OkTriv.triv _ _) _ trivial) (val_spreadS _ _) (fun v _ hv => h v trivial hv)

/-- The block of a call whose product is received in parts: the premise is on the call op. -/
theorem ok_recvBlockS {mine ret : Rets} (hm : mine = P.s) {op : Nat → Pole}
    (hop : ∀ r rest, rest.length + 1 = ret.size → bodyOK P (op r :: rtls rest)) {goal : CGoalL S} :
    Keeps P (InvS P) (Comp.recvBlockS mine ret op goal : CMS Map (Nat × List Nat × Nat)) := by
  unfold Comp.recvBlockS
  refine Keeps.bind (ok_liftS (ok_simpleNextM hm)) fun nex _ => bind_spreadS fun x _ hx => ?_
  obtain ⟨regs, out⟩ := x
  refine bind_liftS_lest fun y _ hy => ?_
  obtain ⟨r0, rest⟩ := y
  refine Keeps.bind (ok_liftS (ok_emit _ ⟨rfl, hop r0 rest ?_⟩)) fun _ _ => Keeps.pure (OkTriv.triv _ _)
  dsimp only at hx hy
  rw [← hx, hy]; rfl

/-- **The call.**  A tail call stands behind the test of the shapes; the entry of the soft call holds the shape
that `+callee-rets` gave for the bell. -/
theorem ok_callLS {env : CallEnv} (he : EnvR P env) (hm : env.mine = P.s)
    {rp rq : CGoalL S → List Nat → CMS Map (NextL S)} (hp : Ok.ok P rp) (hq : Ok.ok P rq) {p q : Nomm}
    {info : Option (Bell × Option Noun × SiteK)} {goal : CGoalL S} {region : List Nat} :
    Keeps P (InvS P) (Comp.callLS env rp rq p q info goal region) := by
  unfold Comp.callLS
  rw_run
  all_goals
    have hr : ∀ {b : Bell} {r : Rets}, calleeRets env b Option.none = some r → P.R b = r := fun h => he _ _ h
  · exact (hr ‹_›).trans (Eq.trans (of_decide_eq_true ‹_›) hm)
  · exact hr ‹_›
  · exact callBody P (key := Option.none) (hr ‹_›) ‹_›
  · exact hr ‹_›

end Formalization.SkaModel.RW
