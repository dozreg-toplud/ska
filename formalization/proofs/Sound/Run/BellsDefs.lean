import proofs.Sound.Run.BellsPrim

/-! # The definitions of the walk keep the bells

One lemma `ok_foo : Ok.ok P foo` per definition in the closure of the walk (`runLCS2` for `mono` `|`, `runLCX` for
`mono` `&`) that is a step of `CM` / `CMS` or takes or hands back ops, in the order of dependency (the list and the
text of `proofs/Sound/Run/NoSubDefs.lean`, over `P`).  `bl_def foo` is the generic tactic on the text of a definition
that is not recursive, `bl_rec foo` the same under the induction of the definition (`fun_induction`).  The proofs that
are not one of these two lines say why. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.BL

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {P : Bell → Prop}

/-- `+spin-split` with a gate that keeps the invariant. -/
theorem ok_spinSplit {σ α β γ : Type} [Ok β] [Ok γ] {I : σ → Prop} {f : α → StateT σ Option (β × γ)}
    (hf : ∀ a, Keeps P I (f a)) {l : List α} : Keeps P I (Lazy.spinSplit f l) := by
  induction l with
  | nil => unfold Lazy.spinSplit; bl_run
  | cons a rest ih => unfold Lazy.spinSplit; bl_run

theorem ok_copyNeed : Ok.ok P (@Comp.copyNeed Map) := by bl_rec Comp.copyNeed

theorem ok_mergeEnt : Ok.ok P (@Comp.Lazy.mergeEnt S _ Map _) := by bl_def Comp.Lazy.mergeEnt

theorem ok_mergeEnts : Ok.ok P (@Comp.Lazy.mergeEnts S _ Map _) := by bl_rec Comp.Lazy.mergeEnts

theorem ok_copyLazyL : Ok.ok P (@Comp.Lazy.copyLazyL S _ Map _) := by bl_def Comp.Lazy.copyLazyL

theorem ok_must : Ok.ok P (@Comp.must Map) := by bl_def Comp.must

theorem ok_mustAt : Ok.ok P (@Comp.mustAt Map _) := by bl_def Comp.mustAt

theorem ok_intoLoop : Ok.ok P (@Comp.intoLoop Map _) := by bl_rec Comp.intoLoop

theorem ok_intoNeed : Ok.ok P (@Comp.intoNeed Map _) := by bl_def Comp.intoNeed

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

theorem ok_intoEnt : Ok.ok P (@Comp.Lazy.intoEnt S _ Map _) := by bl_def Comp.Lazy.intoEnt

theorem ok_intoLoopL : Ok.ok P (@Comp.Lazy.intoLoopL S _ Map _) := by bl_def Comp.Lazy.intoLoopL

theorem ok_splitNeed : Ok.ok P (@Comp.splitNeed Map _) := by bl_def Comp.splitNeed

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

theorem ok_splitEnt : Ok.ok P (@Comp.Lazy.splitEnt S _ Map _) := by bl_def Comp.Lazy.splitEnt

theorem ok_splitLoop : Ok.ok P (@Comp.Lazy.splitLoop S _ Map _) := by bl_def Comp.Lazy.splitLoop

theorem ok_walkEnts : Ok.ok P (@Comp.Lazy.walkEnts S Map) := by bl_rec Comp.Lazy.walkEnts

theorem ok_walkLazy : Ok.ok P (@Comp.Lazy.walkLazy S Map) := by bl_def Comp.Lazy.walkLazy

theorem ok_bombL : Ok.ok P (@Comp.bombL S _ Map _) := by bl_def Comp.bombL

theorem ok_simpleNextL : Ok.ok P (@Comp.simpleNextL S _ Map _) := by bl_def Comp.simpleNextL

theorem ok_lookPath : Ok.ok P (@Comp.lookPath Map) := by bl_rec Comp.lookPath

theorem ok_sureRequireLook : Ok.ok P (@Comp.sureRequireLook S _ Map) := by bl_def Comp.sureRequireLook

theorem ok_kernBoth : Ok.ok P (@Comp.kernBoth Map) := by bl_def Comp.kernBoth

theorem ok_kernLoop : Ok.ok P (@Comp.kernLoop Map) := by bl_rec Comp.kernLoop

theorem ok_kernNeed : Ok.ok P (@Comp.kernNeed Map) := by bl_def Comp.kernNeed

theorem ok_kernGate : Ok.ok P (@Comp.kernGate S _ Map _) := by bl_def Comp.kernGate

theorem ok_kern : Ok.ok P (@Comp.kern S _ Map _) := by bl_def Comp.kern

theorem ok_kerf : Ok.ok P (@Comp.kerf S _ Map _) := by bl_def Comp.kerf

theorem ok_callBlockL : Ok.ok P (@Comp.callBlockL S _ Map _) := by bl_def Comp.callBlockL

theorem ok_copyL : Ok.ok P (@Comp.copyL S _ Map _) := by bl_def Comp.copyL

theorem ok_pastL : Ok.ok P (@Comp.pastL S _ Map _) := by bl_def Comp.pastL

theorem ok_needOrdAllocRegs : Ok.ok P (@Comp.needOrdAllocRegs Map) := by bl_rec Comp.needOrdAllocRegs

theorem ok_callPathL : Ok.ok P (@Comp.callPathL S _ Map _) := by bl_def Comp.callPathL

theorem ok_callL : Ok.ok P (@Comp.callL S _ Map _) := by bl_def Comp.callL

/-- The walk of the text; the raw step in it moves an entry of `soft` and leaves the `Gen` part. -/
theorem ok_softBond : Ok.ok P (@Comp.softBond S _ Map _) := by
  bl_def Comp.softBond
  exact ok_softMove _ _ _ _

theorem ok_softLookA : Ok.ok P (@Comp.softLookA S _ Map) := by bl_def Comp.softLookA

theorem ok_kernGateS : Ok.ok P (@Comp.kernGateS S _ Map _) := by bl_def Comp.kernGateS

theorem ok_walkEntsS : Ok.ok P (@Comp.walkEntsS S Map) := by bl_rec Comp.walkEntsS

theorem ok_walkLazyS : Ok.ok P (@Comp.walkLazyS S Map) := by bl_def Comp.walkLazyS

theorem ok_kernS : Ok.ok P (@Comp.kernS S _ Map _) := by bl_def Comp.kernS

theorem ok_kerfS : Ok.ok P (@Comp.kerfS S _ Map _) := by bl_def Comp.kerfS

theorem ok_mergeEntS : Ok.ok P (@Comp.mergeEntS S _ Map _) := by bl_def Comp.mergeEntS

theorem ok_mergeEntsS : Ok.ok P (@Comp.mergeEntsS S _ Map _) := by bl_rec Comp.mergeEntsS

theorem ok_copyLazyLS : Ok.ok P (@Comp.copyLazyLS S _ Map _) := by bl_def Comp.copyLazyLS

theorem ok_copyLS : Ok.ok P (@Comp.copyLS S _ Map _) := by bl_def Comp.copyLS

/-! ## Products in parts (`proofs/Model/Ska/CompRets.lean`) -/

theorem ok_retsNeed : Ok.ok P (@Comp.retsNeed Map) := by bl_rec Comp.retsNeed

theorem ok_regsN : Ok.ok P (@Comp.regsN Map) := by bl_rec Comp.regsN

theorem ok_retsRegs : Ok.ok P (@Comp.retsRegs Map) := by bl_def Comp.retsRegs

/-- The ops of `rtls` are `%rtl`. -/
theorem ok_rtlsFrom (i : Nat) (l : List Nat) : Ok.ok P (Comp.rtlsFrom i l) := by
  induction l generalizing i with
  | nil => intro x hx; cases hx
  | cons r rs ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact trivial
    · exact ih _ x h

theorem ok_rtls (l : List Nat) : Ok.ok P (Comp.rtls l) := ok_rtlsFrom 1 l

theorem ok_doneNext : Ok.ok P (@Comp.doneNext S _ Map _) := by bl_def Comp.doneNext

theorem ok_simpleNextM : Ok.ok P (@Comp.simpleNextM S _ Map _) := by bl_def Comp.simpleNextM

theorem ok_lest : Ok.ok P (@Comp.lest Map) := by bl_def Comp.lest

theorem ok_wholeOf : Ok.ok P (@Comp.wholeOf Map) := by bl_rec Comp.wholeOf

theorem ok_conv : Ok.ok P (@Comp.conv Map) := by bl_rec Comp.conv

theorem ok_softBack : Ok.ok P (@Comp.softBack Map _) := by bl_def Comp.softBack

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
      · exact trivial
      · exact ih bs l' hl' x hx

theorem ok_keyBlockS : Ok.ok P (@Comp.keyBlockS S _ Map _) := by bl_def Comp.keyBlockS

theorem ok_crashNeed : Ok.ok P (@Comp.crashNeed Map _) := by bl_def Comp.crashNeed

theorem ok_collapseGate : Ok.ok P (@Comp.collapseGate S _ Map _) := by bl_def Comp.collapseGate

theorem ok_crashNeedS : Ok.ok P (@Comp.crashNeedS Map _) := by bl_def Comp.crashNeedS

theorem ok_collapseGateS : Ok.ok P (@Comp.collapseGateS S _ Map _) := by bl_def Comp.collapseGateS

theorem ok_collapseHead : Ok.ok P (@Comp.collapseHead Map _) := by bl_def Comp.collapseHead

theorem ok_collapseLazyAtomL : Ok.ok P (@Comp.collapseLazyAtomL S _ Map _) := by bl_def Comp.collapseLazyAtomL

theorem ok_collapseLazyAtomLS : Ok.ok P (@Comp.collapseLazyAtomLS S _ Map _) := by bl_def Comp.collapseLazyAtomLS

theorem ok_doneBlocks : Ok.ok P (@Comp.doneBlocks Map _) := by bl_def Comp.doneBlocks

theorem ok_forkNeedGo : Ok.ok P (@Comp.forkNeedGo Map) := by bl_rec Comp.forkNeedGo

theorem ok_forkNeed : Ok.ok P (@Comp.forkNeed Map _) := by bl_def Comp.forkNeed

theorem ok_forkSure : Ok.ok P (@Comp.forkSure S Map _) := by bl_def Comp.forkSure

theorem ok_forl : Ok.ok P (@Comp.forl Map _) := by bl_def Comp.forl

theorem ok_softMake : Ok.ok P (@Comp.softMake S _ Map _) := by bl_def Comp.softMake

theorem ok_softIntoLoop : Ok.ok P (@Comp.softIntoLoop S _ Map _) := by bl_rec Comp.softIntoLoop

theorem ok_softInto : Ok.ok P (@Comp.softInto S _ Map _) := by bl_def Comp.softInto

theorem ok_intoEntS : Ok.ok P (@Comp.intoEntS S _ Map _) := by bl_def Comp.intoEntS

theorem ok_intoL : Ok.ok P (@Comp.intoL S _ Map _) := by bl_def Comp.intoL

theorem ok_intoLoopLS : Ok.ok P (@Comp.intoLoopLS S _ Map _) := by bl_def Comp.intoLoopLS

theorem ok_intoLS : Ok.ok P (@Comp.intoLS S _ Map _) := by bl_def Comp.intoLS

theorem ok_lazyBound : Ok.ok P (@Comp.lazyBound S _ Map _) := by bl_def Comp.lazyBound

theorem ok_softOkEnt : Ok.ok P (@Comp.softOkEnt S _ Map _) := by bl_def Comp.softOkEnt

theorem ok_lazySoftOk : Ok.ok P (@Comp.lazySoftOk S _ Map _) := by bl_rec Comp.lazySoftOk

theorem ok_meetMoves : Ok.ok P (@Comp.meetMoves Map _) := by bl_rec Comp.meetMoves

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
    · unfold meet; bl_run
      all_goals (simp only [Need.lsize] at *; omega)
    · unfold wholeInto; bl_run
      all_goals (simp only [Need.lsize] at *; omega)
    · unfold meetLax; bl_run
      all_goals (simp only [Need.lsize] at *; omega)

theorem ok_meet : Ok.ok P (@Comp.meet Map _) := fun o _ l _ t _ => (ok_meet_aux _).1 o l t (Nat.le_refl _)

theorem ok_lerfGate : Ok.ok P (@Comp.lerfGate S _ Map _) := by bl_def Comp.lerfGate

theorem ok_lerf : Ok.ok P (@Comp.lerf S _ Map _) := by bl_def Comp.lerf

theorem ok_lerfGateS : Ok.ok P (@Comp.lerfGateS S _ Map _) := by bl_def Comp.lerfGateS

theorem ok_lerfS : Ok.ok P (@Comp.lerfS S _ Map _) := by bl_def Comp.lerfS

theorem ok_medeLoop : Ok.ok P (@Comp.medeLoop Map _) := by bl_rec Comp.medeLoop

theorem ok_medeGate : Ok.ok P (@Comp.medeGate S _ Map _) := by bl_def Comp.medeGate

theorem ok_medeLoopS : Ok.ok P (@Comp.medeLoopS Map _) := by bl_rec Comp.medeLoopS

theorem ok_medeGateS : Ok.ok P (@Comp.medeGateS S _ Map _) := by bl_def Comp.medeGateS

theorem ok_medeL : Ok.ok P (@Comp.medeL S _ Map _) := by bl_def Comp.medeL

theorem ok_medeLS : Ok.ok P (@Comp.medeLS S _ Map _) := by bl_def Comp.medeLS

theorem ok_pastIfL : Ok.ok P (@Comp.pastIfL S _ Map _) := by bl_def Comp.pastIfL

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
              bl_run
        · exact ⟨fun _ => Option.none, Keeps.none, rfl⟩

theorem ok_sect [HoonMapKeys Map] : Ok.ok P (@Comp.sect S _ Map _ _) := by bl_def Comp.sect

theorem ok_sixNextSimpleC [HoonMapKeys Map] : Ok.ok P (@Comp.sixNextSimpleC S _ Map _ _) := by bl_def Comp.sixNextSimpleC

theorem ok_sixNextLC [HoonMapKeys Map] : Ok.ok P (@Comp.sixNextLC S _ Map _ _) := by bl_def Comp.sixNextLC

theorem ok_splitL : Ok.ok P (@Comp.splitL S _ Map _) := by bl_def Comp.splitL

set_option maxHeartbeats 3200000 in
/-- The walk with no soft calls (the soft walk runs it at `%1` only), by the induction on the formula.  The
hint cases read the first argument, so it is taken apart there. -/
theorem ok_runLCX [HoonMapKeys Map] : Ok.ok P (@Comp.runLCX S _ Map _ _) := by
  intro env _ call hcall hint _ nm
  induction nm generalizing hint <;> intro hnm goal _ region _ <;>
    first
    | (simp only [runLCX]; bl_run)
    | (rcases hint with _ | ⟨snd, mono⟩ <;> simp only [runLCX] <;> bl_run)

theorem ok_runLCG [HoonMapKeys Map] : Ok.ok P (@Comp.runLCG S _ Map _ _) := by bl_def Comp.runLCG

theorem ok_runLC [HoonMapKeys Map] : Ok.ok P (@Comp.runLC S _ Map _ _) := by bl_def Comp.runLC

theorem ok_softFromEnt : Ok.ok P (@Comp.softFromEnt S _ Map _) := by bl_def Comp.softFromEnt

theorem ok_softFromEnts : Ok.ok P (@Comp.softFromEnts S _ Map _) := by bl_rec Comp.softFromEnts

/-- A raw step: the state is read, then `softFromEnts` runs. -/
theorem ok_softFrom : Ok.ok P (@Comp.softFrom S _ Map _) := fun axe _ laz _ => ⟨fun s a s' e hi => by
  unfold softFrom at e
  split at e
  · cases e; exact ⟨hi, trivial⟩
  · split at e
    · cases e; exact ⟨hi, trivial⟩
    · exact (Keeps.map (ok_softFromEnts axe trivial laz.ents (OkTriv.triv _ _)) (fun _ _ => trivial)).keep s a s' e hi⟩

theorem ok_sixNextSimpleCS [HoonMapKeys Map] : Ok.ok P (@Comp.sixNextSimpleCS S _ Map _ _) := by bl_def Comp.sixNextSimpleCS

theorem ok_sixNextLCS [HoonMapKeys Map] : Ok.ok P (@Comp.sixNextLCS S _ Map _ _) := by bl_def Comp.sixNextLCS

theorem ok_softSplit : Ok.ok P (@Comp.softSplit S _ Map _) := by bl_def Comp.softSplit

theorem ok_splitEntS : Ok.ok P (@Comp.splitEntS S _ Map _) := by bl_def Comp.splitEntS

theorem ok_splitLoopS : Ok.ok P (@Comp.splitLoopS S _ Map _) := by bl_def Comp.splitLoopS

theorem ok_splitLS : Ok.ok P (@Comp.splitLS S _ Map _) := by bl_def Comp.splitLS

theorem ok_spread : Ok.ok P (@Comp.spread S _ Map _) := by bl_rec Comp.spread

theorem ok_spreadS : Ok.ok P (@Comp.spreadS S _ Map _) := by bl_rec Comp.spreadS

/-- The walk of the text; the call op is the argument at a register, the ops behind it are `rtls`. -/
theorem ok_recvBlock : Ok.ok P (@Comp.recvBlock S _ Map _) := by
  intro mine _ ret _ op hop goal _
  unfold Comp.recvBlock
  bl_run
  exact ⟨hop _ trivial, ok_rtls _⟩

/-- The walk of the text; the call op is the argument at a register, the ops behind it are `rtls`. -/
theorem ok_recvBlockS : Ok.ok P (@Comp.recvBlockS S _ Map _) := by
  intro mine _ ret _ op hop goal _
  unfold Comp.recvBlockS
  bl_run
  exact ⟨hop _ trivial, ok_rtls _⟩

theorem ok_callLS : Ok.ok P (@Comp.callLS S _ Map _) := by bl_def Comp.callLS


end Formalization.SkaModel.BL
