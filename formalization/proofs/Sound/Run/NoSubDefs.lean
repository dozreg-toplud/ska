import proofs.Sound.Run.NoSubPrim

/-! # Every definition under the soft walk keeps `NoSubB`

One lemma `ok_foo : Ok.ok foo` per definition in the closure of `runLCS2` that is a step of `CM` / `CMS` or
takes or hands back ops, in the order of dependency.  `ns_def foo` is the generic tactic on the text of a
definition that is not recursive, `ns_rec foo` the same under the induction of the definition
(`fun_induction`).  The proofs that are not one of these two lines say why. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.NS

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The proof of `Ok.ok foo` for a recursive definition: its arguments, its induction, the walk of each case. -/
macro "ns_rec" f:ident : tactic => `(tactic| ((repeat intro _); fun_induction $f <;> ns_run))

/-- `+spin-split` with a gate that keeps the invariant. -/
theorem ok_spinSplit {σ α β γ : Type} [Ok β] [Ok γ] {I : σ → Prop} {f : α → StateT σ Option (β × γ)}
    (hf : ∀ a, Keeps I (f a)) {l : List α} : Keeps I (Lazy.spinSplit f l) := by
  induction l with
  | nil => unfold Lazy.spinSplit; ns_run
  | cons a rest ih => unfold Lazy.spinSplit; ns_run

theorem ok_copyNeed : Ok.ok (@Comp.copyNeed Map) := by ns_rec Comp.copyNeed

theorem ok_mergeEnt : Ok.ok (@Comp.Lazy.mergeEnt S _ Map _) := by ns_def Comp.Lazy.mergeEnt

theorem ok_mergeEnts : Ok.ok (@Comp.Lazy.mergeEnts S _ Map _) := by ns_rec Comp.Lazy.mergeEnts

theorem ok_copyLazyL : Ok.ok (@Comp.Lazy.copyLazyL S _ Map _) := by ns_def Comp.Lazy.copyLazyL

theorem ok_must : Ok.ok (@Comp.must Map) := by ns_def Comp.must

theorem ok_mustAt : Ok.ok (@Comp.mustAt Map _) := by ns_def Comp.mustAt

theorem ok_intoLoop : Ok.ok (@Comp.intoLoop Map _) := by ns_rec Comp.intoLoop

theorem ok_intoNeed : Ok.ok (@Comp.intoNeed Map _) := by ns_def Comp.intoNeed

/-- A raw step: the looks are parted purely, the need by `intoNeed`. -/
theorem ok_intoSure : Ok.ok (@Comp.intoSure S _ Map _) := fun axe _ sur _ o _ => ⟨fun g a g' e hi => by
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
      exact ⟨((ok_intoNeed axe trivial sur.ned trivial o trivial).keep g _ _ h2 hi).1, OkTriv.triv _⟩⟩

theorem ok_intoEnt : Ok.ok (@Comp.Lazy.intoEnt S _ Map _) := by ns_def Comp.Lazy.intoEnt

theorem ok_intoLoopL : Ok.ok (@Comp.Lazy.intoLoopL S _ Map _) := by ns_def Comp.Lazy.intoLoopL

theorem ok_splitNeed : Ok.ok (@Comp.splitNeed Map _) := by ns_def Comp.splitNeed

/-- A raw step: the looks are split purely, the need by `splitNeed`. -/
theorem ok_splitSure : Ok.ok (@Comp.splitSure S _ Map _) := fun sur _ o _ => ⟨fun g a g' e hi => by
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
      exact ⟨((ok_splitNeed sur.ned trivial o trivial).keep g _ _ h2 hi).1, OkTriv.triv _⟩⟩

theorem ok_splitEnt : Ok.ok (@Comp.Lazy.splitEnt S _ Map _) := by ns_def Comp.Lazy.splitEnt

theorem ok_splitLoop : Ok.ok (@Comp.Lazy.splitLoop S _ Map _) := by ns_def Comp.Lazy.splitLoop

theorem ok_walkEnts : Ok.ok (@Comp.Lazy.walkEnts S Map) := by ns_rec Comp.Lazy.walkEnts

theorem ok_walkLazy : Ok.ok (@Comp.Lazy.walkLazy S Map) := by ns_def Comp.Lazy.walkLazy

theorem ok_bombL : Ok.ok (@Comp.bombL S _ Map _) := by ns_def Comp.bombL

theorem ok_simpleNextL : Ok.ok (@Comp.simpleNextL S _ Map _) := by ns_def Comp.simpleNextL

theorem ok_lookPath : Ok.ok (@Comp.lookPath Map) := by ns_rec Comp.lookPath

theorem ok_sureRequireLook : Ok.ok (@Comp.sureRequireLook S _ Map) := by ns_def Comp.sureRequireLook

theorem ok_kernBoth : Ok.ok (@Comp.kernBoth Map) := by ns_def Comp.kernBoth

theorem ok_kernLoop : Ok.ok (@Comp.kernLoop Map) := by ns_rec Comp.kernLoop

theorem ok_kernNeed : Ok.ok (@Comp.kernNeed Map) := by ns_def Comp.kernNeed

theorem ok_kernGate : Ok.ok (@Comp.kernGate S _ Map _) := by ns_def Comp.kernGate

theorem ok_kern : Ok.ok (@Comp.kern S _ Map _) := by ns_def Comp.kern

theorem ok_kerf : Ok.ok (@Comp.kerf S _ Map _) := by ns_def Comp.kerf

theorem ok_callBlockL : Ok.ok (@Comp.callBlockL S _ Map _) := by ns_def Comp.callBlockL

theorem ok_copyL : Ok.ok (@Comp.copyL S _ Map _) := by ns_def Comp.copyL

theorem ok_pastL : Ok.ok (@Comp.pastL S _ Map _) := by ns_def Comp.pastL

theorem ok_needOrdAllocRegs : Ok.ok (@Comp.needOrdAllocRegs Map) := by ns_rec Comp.needOrdAllocRegs

theorem ok_callPathL : Ok.ok (@Comp.callPathL S _ Map _) := by ns_def Comp.callPathL

theorem ok_callL : Ok.ok (@Comp.callL S _ Map _) := by ns_def Comp.callL

/-- The walk of the text; the raw step in it moves an entry of `soft` and leaves the `Gen` part. -/
theorem ok_softBond : Ok.ok (@Comp.softBond S _ Map _) := by
  ns_def Comp.softBond
  exact Keeps.of_g_map (fun _ _ => rfl) (fun _ _ => trivial)

theorem ok_softLookA : Ok.ok (@Comp.softLookA S _ Map) := by ns_def Comp.softLookA

theorem ok_kernGateS : Ok.ok (@Comp.kernGateS S _ Map _) := by ns_def Comp.kernGateS

theorem ok_walkEntsS : Ok.ok (@Comp.walkEntsS S Map) := by ns_rec Comp.walkEntsS

theorem ok_walkLazyS : Ok.ok (@Comp.walkLazyS S Map) := by ns_def Comp.walkLazyS

theorem ok_kernS : Ok.ok (@Comp.kernS S _ Map _) := by ns_def Comp.kernS

theorem ok_kerfS : Ok.ok (@Comp.kerfS S _ Map _) := by ns_def Comp.kerfS

theorem ok_mergeEntS : Ok.ok (@Comp.mergeEntS S _ Map _) := by ns_def Comp.mergeEntS

theorem ok_mergeEntsS : Ok.ok (@Comp.mergeEntsS S _ Map _) := by ns_rec Comp.mergeEntsS

theorem ok_copyLazyLS : Ok.ok (@Comp.copyLazyLS S _ Map _) := by ns_def Comp.copyLazyLS

theorem ok_copyLS : Ok.ok (@Comp.copyLS S _ Map _) := by ns_def Comp.copyLS

/-! ## Products in parts (`proofs/Model/Ska/CompRets.lean`) -/

theorem ok_retsNeed : Ok.ok (@Comp.retsNeed Map) := by ns_rec Comp.retsNeed

theorem ok_regsN : Ok.ok (@Comp.regsN Map) := by ns_rec Comp.regsN

theorem ok_retsRegs : Ok.ok (@Comp.retsRegs Map) := by ns_def Comp.retsRegs

/-- The ops of `rtls` are `%rtl`. -/
theorem ok_rtlsFrom (i : Nat) (l : List Nat) : Ok.ok (Comp.rtlsFrom i l) := by
  induction l generalizing i with
  | nil => intro x hx; cases hx
  | cons r rs ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact rfl
    · exact ih _ x h

theorem ok_rtls (l : List Nat) : Ok.ok (Comp.rtls l) := ok_rtlsFrom 1 l

theorem ok_doneNext : Ok.ok (@Comp.doneNext S _ Map _) := by ns_def Comp.doneNext

theorem ok_simpleNextM : Ok.ok (@Comp.simpleNextM S _ Map _) := by ns_def Comp.simpleNextM

theorem ok_lest : Ok.ok (@Comp.lest Map) := by ns_def Comp.lest

theorem ok_wholeOf : Ok.ok (@Comp.wholeOf Map) := by ns_rec Comp.wholeOf

theorem ok_conv : Ok.ok (@Comp.conv Map) := by ns_rec Comp.conv

theorem ok_keyBlockS : Ok.ok (@Comp.keyBlockS S _ Map _) := by ns_def Comp.keyBlockS

theorem ok_crashNeed : Ok.ok (@Comp.crashNeed Map _) := by ns_def Comp.crashNeed

theorem ok_collapseGate : Ok.ok (@Comp.collapseGate S _ Map _) := by ns_def Comp.collapseGate

theorem ok_crashNeedS : Ok.ok (@Comp.crashNeedS Map _) := by ns_def Comp.crashNeedS

theorem ok_collapseGateS : Ok.ok (@Comp.collapseGateS S _ Map _) := by ns_def Comp.collapseGateS

theorem ok_collapseHead : Ok.ok (@Comp.collapseHead Map _) := by ns_def Comp.collapseHead

theorem ok_collapseLazyAtomL : Ok.ok (@Comp.collapseLazyAtomL S _ Map _) := by ns_def Comp.collapseLazyAtomL

theorem ok_collapseLazyAtomLS : Ok.ok (@Comp.collapseLazyAtomLS S _ Map _) := by ns_def Comp.collapseLazyAtomLS

theorem ok_doneBlocks : Ok.ok (@Comp.doneBlocks Map _) := by ns_def Comp.doneBlocks

theorem ok_forkNeedGo : Ok.ok (@Comp.forkNeedGo Map) := by ns_rec Comp.forkNeedGo

theorem ok_forkNeed : Ok.ok (@Comp.forkNeed Map _) := by ns_def Comp.forkNeed

theorem ok_forkSure : Ok.ok (@Comp.forkSure S Map _) := by ns_def Comp.forkSure

theorem ok_forl : Ok.ok (@Comp.forl Map _) := by ns_def Comp.forl

theorem ok_softMake : Ok.ok (@Comp.softMake S _ Map _) := by ns_def Comp.softMake

theorem ok_softIntoLoop : Ok.ok (@Comp.softIntoLoop S _ Map _) := by ns_rec Comp.softIntoLoop

theorem ok_softInto : Ok.ok (@Comp.softInto S _ Map _) := by ns_def Comp.softInto

theorem ok_intoEntS : Ok.ok (@Comp.intoEntS S _ Map _) := by ns_def Comp.intoEntS

theorem ok_intoL : Ok.ok (@Comp.intoL S _ Map _) := by ns_def Comp.intoL

theorem ok_intoLoopLS : Ok.ok (@Comp.intoLoopLS S _ Map _) := by ns_def Comp.intoLoopLS

theorem ok_intoLS : Ok.ok (@Comp.intoLS S _ Map _) := by ns_def Comp.intoLS

theorem ok_lazyBound : Ok.ok (@Comp.lazyBound S _ Map _) := by ns_def Comp.lazyBound

theorem ok_softOkEnt : Ok.ok (@Comp.softOkEnt S _ Map _) := by ns_def Comp.softOkEnt

theorem ok_lazySoftOk : Ok.ok (@Comp.lazySoftOk S _ Map _) := by ns_rec Comp.lazySoftOk

theorem ok_meetMoves : Ok.ok (@Comp.meetMoves Map _) := by ns_rec Comp.meetMoves

/-- `+meet`, `+whole-into`, `+meet-lax`: one recursion of three functions, by its measure. -/
theorem ok_meet_aux (n : Nat) :
    (∀ o l t, 3 * l.lsize + 2 ≤ n → Keeps (fun g : Gen Map => NoSubB g.blocks) (meet o l t)) ∧
    (∀ o l d, 3 * l.lsize + 1 ≤ n → Keeps (fun g : Gen Map => NoSubB g.blocks) (wholeInto o l d)) ∧
    (∀ o g r h tt t, 3 * (Need.lax g r h tt).lsize ≤ n →
      Keeps (fun g : Gen Map => NoSubB g.blocks) (meetLax o g r h tt t)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have hM : ∀ o l t, 3 * l.lsize + 2 < n → Keeps (fun g : Gen Map => NoSubB g.blocks) (meet o l t) :=
      fun o l t h => (ih _ h).1 o l t (Nat.le_refl _)
    have hW : ∀ o l d, 3 * l.lsize + 1 < n → Keeps (fun g : Gen Map => NoSubB g.blocks) (wholeInto o l d) :=
      fun o l d h => (ih _ h).2.1 o l d (Nat.le_refl _)
    have hL : ∀ o g r h tt t, 3 * (Need.lax g r h tt).lsize < n →
        Keeps (fun g : Gen Map => NoSubB g.blocks) (meetLax o g r h tt t) :=
      fun o g r h tt t hn => (ih _ hn).2.2 o g r h tt t (Nat.le_refl _)
    clear ih
    refine ⟨fun o l t hn => ?_, fun o l d hn => ?_, fun o g r h tt t hn => ?_⟩
    · unfold meet; ns_run
      all_goals (simp only [Need.lsize] at *; omega)
    · unfold wholeInto; ns_run
      all_goals (simp only [Need.lsize] at *; omega)
    · unfold meetLax; ns_run
      all_goals (simp only [Need.lsize] at *; omega)

theorem ok_meet : Ok.ok (@Comp.meet Map _) := fun o _ l _ t _ => (ok_meet_aux _).1 o l t (Nat.le_refl _)

theorem ok_lerfGate : Ok.ok (@Comp.lerfGate S _ Map _) := by ns_def Comp.lerfGate

theorem ok_lerf : Ok.ok (@Comp.lerf S _ Map _) := by ns_def Comp.lerf

theorem ok_lerfGateS : Ok.ok (@Comp.lerfGateS S _ Map _) := by ns_def Comp.lerfGateS

theorem ok_lerfS : Ok.ok (@Comp.lerfS S _ Map _) := by ns_def Comp.lerfS

theorem ok_medeLoop : Ok.ok (@Comp.medeLoop Map _) := by ns_rec Comp.medeLoop

theorem ok_medeGate : Ok.ok (@Comp.medeGate S _ Map _) := by ns_def Comp.medeGate

theorem ok_medeLoopS : Ok.ok (@Comp.medeLoopS Map _) := by ns_rec Comp.medeLoopS

theorem ok_medeGateS : Ok.ok (@Comp.medeGateS S _ Map _) := by ns_def Comp.medeGateS

theorem ok_medeL : Ok.ok (@Comp.medeL S _ Map _) := by ns_def Comp.medeL

theorem ok_medeLS : Ok.ok (@Comp.medeLS S _ Map _) := by ns_def Comp.medeLS

theorem ok_pastIfL : Ok.ok (@Comp.pastIfL S _ Map _) := by ns_def Comp.pastIfL

/-- A raw step: three blocks are read, then the `rep`s and the three `jab`s run. -/
theorem ok_sectThread [HoonMapKeys Map] : Ok.ok (@Comp.sectThread Map _ _) :=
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
              ns_run
        · exact ⟨fun _ => Option.none, Keeps.none, rfl⟩

theorem ok_sect [HoonMapKeys Map] : Ok.ok (@Comp.sect S _ Map _ _) := by ns_def Comp.sect

theorem ok_sixNextSimpleC [HoonMapKeys Map] : Ok.ok (@Comp.sixNextSimpleC S _ Map _ _) := by ns_def Comp.sixNextSimpleC

theorem ok_sixNextLC [HoonMapKeys Map] : Ok.ok (@Comp.sixNextLC S _ Map _ _) := by ns_def Comp.sixNextLC

theorem ok_splitL : Ok.ok (@Comp.splitL S _ Map _) := by ns_def Comp.splitL

set_option maxHeartbeats 3200000 in
/-- The walk with no soft calls (the soft walk runs it at `%1` only), by the induction on the formula.  The
hint cases read the first argument, so it is taken apart there. -/
theorem ok_runLCX [HoonMapKeys Map] : Ok.ok (@Comp.runLCX S _ Map _ _) := by
  intro env _ call hcall hint _ nm _
  induction nm generalizing hint <;> intro goal _ region _ <;>
    first
    | (simp only [runLCX]; ns_run)
    | (rcases hint with _ | ⟨snd, mono⟩ <;> simp only [runLCX] <;> ns_run)

theorem ok_runLCG [HoonMapKeys Map] : Ok.ok (@Comp.runLCG S _ Map _ _) := by ns_def Comp.runLCG

theorem ok_runLC [HoonMapKeys Map] : Ok.ok (@Comp.runLC S _ Map _ _) := by ns_def Comp.runLC

theorem ok_softFromEnt : Ok.ok (@Comp.softFromEnt S _ Map _) := by ns_def Comp.softFromEnt

theorem ok_softFromEnts : Ok.ok (@Comp.softFromEnts S _ Map _) := by ns_rec Comp.softFromEnts

/-- A raw step: the state is read, then `softFromEnts` runs. -/
theorem ok_softFrom : Ok.ok (@Comp.softFrom S _ Map _) := fun axe _ laz _ => ⟨fun s a s' e hi => by
  unfold softFrom at e
  split at e
  · cases e; exact ⟨hi, trivial⟩
  · split at e
    · cases e; exact ⟨hi, trivial⟩
    · exact (Keeps.map (ok_softFromEnts axe trivial laz.ents (OkTriv.triv _)) (fun _ _ => trivial)).keep s a s' e hi⟩

theorem ok_sixNextSimpleCS [HoonMapKeys Map] : Ok.ok (@Comp.sixNextSimpleCS S _ Map _ _) := by ns_def Comp.sixNextSimpleCS

theorem ok_sixNextLCS [HoonMapKeys Map] : Ok.ok (@Comp.sixNextLCS S _ Map _ _) := by ns_def Comp.sixNextLCS

theorem ok_softSplit : Ok.ok (@Comp.softSplit S _ Map _) := by ns_def Comp.softSplit

theorem ok_splitEntS : Ok.ok (@Comp.splitEntS S _ Map _) := by ns_def Comp.splitEntS

theorem ok_splitLoopS : Ok.ok (@Comp.splitLoopS S _ Map _) := by ns_def Comp.splitLoopS

theorem ok_splitLS : Ok.ok (@Comp.splitLS S _ Map _) := by ns_def Comp.splitLS

theorem ok_spread : Ok.ok (@Comp.spread S _ Map _) := by ns_rec Comp.spread

theorem ok_spreadS : Ok.ok (@Comp.spreadS S _ Map _) := by ns_rec Comp.spreadS

/-- The walk of the text; the call op is the argument at a register, the ops behind it are `rtls`. -/
theorem ok_recvBlock : Ok.ok (@Comp.recvBlock S _ Map _) := by
  intro mine _ ret _ op hop goal _
  unfold Comp.recvBlock
  ns_run
  exact ⟨hop _ trivial, ok_rtls _⟩

/-- The walk of the text; the call op is the argument at a register, the ops behind it are `rtls`. -/
theorem ok_recvBlockS : Ok.ok (@Comp.recvBlockS S _ Map _) := by
  intro mine _ ret _ op hop goal _
  unfold Comp.recvBlockS
  ns_run
  exact ⟨hop _ trivial, ok_rtls _⟩

theorem ok_callLS : Ok.ok (@Comp.callLS S _ Map _) := by ns_def Comp.callLS


end Formalization.SkaModel.NS
