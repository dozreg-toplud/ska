import proofs.Sound.Run.RunOpsNext
import proofs.Sound.Run.RunTenLaw

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The arms that read `sofp.gen`, at a state where no label names a part

At mono `&` no soft call is ever made, so `sofp.gen` is empty for the whole run of a body.  At such a state
(`NoPart s`) an arm of `+run` that reads `sofp.gen` is its plain counterpart, lifted: the lift equations.
`proofs/Sound/Run` has them for `+split` (`splitLS_lift`), `+into` (`intoLS_lift`) and `+collapse-lazy-atom`
(`collapseLS_lift`); here are the others that `runLCS2` calls:

* `copyLS_lift` (`+copy`), `medeLS_lift` (`+mede`), `softFrom_lift` (`+soft-from` does nothing),
  `kerfS_lift` (`+kerf`), `lerfS_lift` (`+lerf`: `+lazy-soft-ok` says yes), and
* `sixNextSimpleCS_lift`, `sixNextLCS_lift` (the case `%6` toward `%next`), over runs that are lifted at every
  state with no part.

These lemmas are about the models of `proofs/Model/Ska` only and belong to `proofs/Sound/Run` by nature (next to
`splitLS_lift`, `RunConsLaw.lean`); they are here with the proofs that use them.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-- No label names a part: `sofp.gen` is empty. -/
abbrev NoPart (s : GenSf TM) : Prop := ∀ l, HoonMap.get s.sofp l = none

theorem sofpGet_none {s : GenSf TM} (hs : NoPart s) (l : Nat) : sofpGet l s = some (Option.none, s) := by
  show some (HoonMap.get s.sofp l, s) = _
  rw [hs l]

/-- A lifted step keeps "no part". -/
theorem NoPart.lift {α : Type} {m : CM TM α} {s s' : GenSf TM} {a : α} (hs : NoPart s)
    (h : liftS m s = some (a, s')) : NoPart s' := fun l => by rw [liftS_sofp h]; exact hs l

theorem cms_bind_unit (m : CMS TM Unit) (s : GenSf TM) : (m >>= fun _ => (pure () : CMS TM Unit)) s = m s := by
  show (m s).bind _ = _
  cases m s <;> rfl

/-! ## `+copy` -/

theorem mergeEntS_lift (idx : TM (LazyEnt LS)) (e : LazyEnt LS) (s : GenSf TM) (hs : NoPart s) :
    mergeEntS idx e s = liftS (mergeEnt idx e) s := by
  unfold mergeEntS mergeEnt
  cases h : HoonMap.get idx e.o with
  | none => rfl
  | some m =>
    dsimp only
    rw [cms_bind_some _ (sofpGet_none hs e.o)]

theorem mergeEntsS_lift (idx : TM (LazyEnt LS)) : ∀ (es : List (LazyEnt LS)) (s : GenSf TM), NoPart s →
    mergeEntsS idx es s = liftS (mergeEnts idx es) s
  | [], _, _ => rfl
  | e :: rest, s, hs => by
    simp only [mergeEntsS, mergeEnts]
    exact liftP_bind (mergeEntS_lift idx e) (fun e' s hs =>
      liftP_bind (mergeEntsS_lift idx rest) (fun r _ _ => by rfl) s hs) s hs

theorem copyLazyLS_lift (o : Nat) (first second : Lazy LS) (s : GenSf TM) (hs : NoPart s) :
    copyLazyLS o first second s = liftS (copyLazyL o first second) s := by
  unfold copyLazyLS copyLazyL
  refine liftP_bind (fun _ _ => rfl) (fun ⟨ned, ops⟩ s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun _ s hs => ?_) s hs
  dsimp only
  by_cases h2 : second.ents.isEmpty = true
  · rw [ite_eq_left h2, ite_eq_left h2]; rfl
  · rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h1 : first.ents.isEmpty = true
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases ht : (!(tagsOnce (second.ents.map fun e => e.o))) = true
      · rw [ite_eq_left ht, ite_eq_left ht]; rfl
      · rw [ite_eq_right ht, ite_eq_right ht]
        exact liftP_bind (mergeEntsS_lift _ _) (fun merged _ _ => by rfl) s hs

/-- **`+copy` reading `sofp.gen` is `+copy` without it, in a state with no part.** -/
theorem copyLS_lift (first : NextL LS) (second : Lazy LS) (s : GenSf TM) (hs : NoPart s) :
    copyLS first second s = liftS (copyL first second) s := by
  unfold copyLS copyL
  exact liftP_bind (fun _ _ => rfl) (fun o s hs =>
    liftP_bind (copyLazyLS_lift o _ _) (fun _ _ _ => by rfl) s hs) s hs

/-! ## `+mede` -/

theorem crashNeedS_lift (o : Nat) (atom : Sum Nat Nat) (ned : Need) (x : Nat) (s : GenSf TM) (hs : NoPart s) :
    crashNeedS o atom ned x s = liftS (crashNeed o atom ned) s := by
  unfold crashNeedS
  rw [cms_bind_some _ (sofpGet_none hs o)]
  cases atom with
  | inr p => rfl
  | inl n =>
    dsimp only
    unfold crashNeed
    dsimp only
    rw [liftS_bind]

theorem medeLoopS_lift (o : Nat) : ∀ (ned : Need) (som : Noun) (s : GenSf TM), NoPart s →
    medeLoopS o o false som ned 1 s = liftS (medeLoop o som ned) s
  | Need.none, som, s, _ => by simp only [medeLoopS, medeLoop]; rfl
  | Need.this r, som, s, _ => by simp only [medeLoopS, medeLoop]
  | Need.lax g r h t, som, s, _ => by simp only [medeLoopS, medeLoop]
  | Need.pair p q, Noun.atom n, s, hs => by
    simp only [medeLoopS, medeLoop]
    exact crashNeedS_lift o _ _ _ s hs
  | Need.pair p q, Noun.cell a b, s, hs => by
    simp only [medeLoopS, medeLoop, Bool.false_eq_true, ite_false]
    exact liftP_bind (medeLoopS_lift o p a) (fun _ s hs => medeLoopS_lift o q b s hs) s hs
  | Need.both r h t, Noun.atom n, s, hs => by
    simp only [medeLoopS, medeLoop]
    exact crashNeedS_lift o _ _ _ s hs
  | Need.both r h t, Noun.cell a b, s, hs => by
    simp only [medeLoopS, medeLoop, Bool.false_eq_true, ite_false]
    exact liftP_bind (fun _ _ => rfl) (fun _ s hs =>
      liftP_bind (medeLoopS_lift o h a) (fun _ s hs => medeLoopS_lift o t b s hs) s hs) s hs

theorem medeGateS_lift (som : Noun) (o : Nat) (sur : Sure LS) (s : GenSf TM) (hs : NoPart s) :
    medeGateS som o sur s = liftS (medeGate som o sur) s := by
  unfold medeGateS medeGate
  rw [cms_bind_some _ (sofpGet_none hs o)]
  refine (cms_bind_some _ (show softLookA Option.none sur.lok s = some ((), s) from rfl)).trans ?_
  refine liftP_bind (fun _ _ => rfl) (fun ⟨ned, lop⟩ s hs => ?_) s hs
  simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false]
  refine liftP_bind (fun _ _ => rfl) (fun _ s hs => ?_) s hs
  exact (cms_bind_unit _ s).trans (medeLoopS_lift o ned som s hs)

/-- **`+mede` reading `sofp.gen` is `+mede` without it, in a state with no part.** -/
theorem medeLS_lift (th : Jmp) (som : Noun) (laz : Lazy LS) (s : GenSf TM) (hs : NoPart s) :
    medeLS th som laz s = liftS (medeL th som laz) s := by
  unfold medeLS medeL
  refine liftP_bind (fun _ _ => rfl) (fun o s hs => ?_) s hs
  have eL : ∀ (F : GenSf TM → CMS TM Nat), (get >>= F) s = F s s := fun _ => rfl
  have eR : ∀ (G : Gen TM → CM TM Nat), liftS (get >>= G) s = liftS (G s.g) s := fun _ => rfl
  rw [eL, eR]
  by_cases hd : s.g.drop = true
  · rw [ite_eq_left hd, ite_eq_left hd]; rfl
  · rw [ite_eq_right hd, ite_eq_right hd]
    refine liftP_bind (g := fun _ => pure o) (fun s hs => ?_) (fun _ _ _ => rfl) s hs
    unfold walkLazyS walkLazy
    exact liftP_bind (medeGateS_lift som o _)
      (fun _ s hs => walkEntsS_lift (fun o' sur s hs => medeGateS_lift som o' sur s hs) _ s hs) s hs

/-! ## `+soft-from` -/

/-- **`+soft-from` does nothing in a state with no part.** -/
theorem softFrom_lift (ax : Nat) (laz : Lazy LS) (s : GenSf TM) (hs : NoPart s) :
    softFrom ax laz s = some (laz, s) :=
  softFrom_noSoft ax (fun e _ => hs e.o)

/-! ## `+kerf` -/

theorem kernGateS_lift (r o oLaz : Nat) (sur : Sure LS) (s : GenSf TM) (hs : NoPart s) :
    kernGateS r o oLaz sur s = liftS (kernGate r o oLaz sur) s := by
  unfold kernGateS kernGate
  rw [cms_bind_some _ (sofpGet_none hs oLaz)]
  refine (cms_bind_some _ (show softLookA Option.none sur.lok s = some ((), s) from rfl)).trans ?_
  refine liftP_bind (fun _ _ => rfl) (fun ⟨ned, lop⟩ s hs => ?_) s hs
  dsimp only
  by_cases hn : ned = Need.none
  · rw [ite_eq_left hn, ite_eq_left hn]; rfl
  · rw [ite_eq_right hn, ite_eq_right hn]

theorem kernS_lift (o : Nat) (laz : Lazy LS) (s : GenSf TM) (hs : NoPart s) :
    kernS o laz s = liftS (kern o laz) s := by
  unfold kernS kern
  refine liftP_bind (fun _ _ => rfl) (fun r s hs => ?_) s hs
  have eL : ∀ (F : GenSf TM → CMS TM Nat), (get >>= F) s = F s s := fun _ => rfl
  have eR : ∀ (G : Gen TM → CM TM Nat), liftS (get >>= G) s = liftS (G s.g) s := fun _ => rfl
  rw [eL, eR]
  by_cases hd : s.g.drop = true
  · rw [ite_eq_left hd, ite_eq_left hd]; rfl
  · rw [ite_eq_right hd, ite_eq_right hd]
    refine liftP_bind (g := fun _ => pure r) (fun s hs => ?_) (fun _ _ _ => rfl) s hs
    unfold walkLazyS walkLazy
    exact liftP_bind (kernGateS_lift r o o _)
      (fun _ s hs => walkEntsS_lift (fun o' sur s hs => kernGateS_lift r o o' sur s hs) _ s hs) s hs

/-- **`+kerf` reading `sofp.gen` is `+kerf` without it, in a state with no part.** -/
theorem kerfS_lift (nex : NextL LS) (s : GenSf TM) (hs : NoPart s) : kerfS nex s = liftS (kerf nex) s := by
  unfold kerfS kerf
  exact liftP_bind (fun _ _ => rfl) (fun o s hs =>
    liftP_bind (kernS_lift o _) (fun _ _ _ => by rfl) s hs) s hs

/-! ## `+lerf` -/

theorem lazySoftOk_none (lo : NeedOrd) : ∀ (es : List (LazyEnt LS)) (s : GenSf TM), NoPart s →
    lazySoftOk lo es s = some (true, s)
  | [], _, _ => rfl
  | e :: rest, s, hs => by
    have h1 : softOkEnt lo e s = some (true, s) := by
      unfold softOkEnt
      rw [cms_bind_some _ (sofpGet_none hs e.o)]; rfl
    simp only [lazySoftOk]
    rw [cms_bind_some _ h1]
    exact lazySoftOk_none lo rest s hs

theorem lerfGateS_lift (l : Need) (oLaz : Nat) (sur : Sure LS) (s : GenSf TM) (hs : NoPart s) :
    lerfGateS l oLaz sur s = liftS (lerfGate l oLaz sur) s := by
  unfold lerfGateS lerfGate
  rw [cms_bind_some _ (sofpGet_none hs oLaz)]
  refine (cms_bind_some _ (show softLookA Option.none sur.lok s = some ((), s) from rfl)).trans ?_
  refine liftP_bind (fun _ _ => rfl) (fun ⟨t, lop⟩ s hs => ?_) s hs
  dsimp only
  by_cases hn : t = Need.none
  · rw [ite_eq_left hn, ite_eq_left hn]; rfl
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- **`+lerf` reading `sofp.gen` is `+lerf` without it, in a state with no part** (`+lazy-soft-ok` says yes). -/
theorem lerfS_liftL (nex : NextL LS) (q r : Nomm) (lay : Nomm → Lay → Option Lay) (s : GenSf TM) (hs : NoPart s) :
    lerfS nex q r lay s = liftS (lerf nex q r lay) s := by
  unfold lerfS lerf
  refine liftP_bind (fun _ _ => rfl) (fun lo s hs => ?_) s hs
  rw [cms_bind_some _ (lazySoftOk_none lo _ s hs)]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  refine liftP_bind (fun _ _ => rfl) (fun l s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun o s hs => ?_) s hs
  have eL : ∀ (F : GenSf TM → CMS TM (Option (NextL LS))), (get >>= F) s = F s s := fun _ => rfl
  have eR : ∀ (G : Gen TM → CM TM (Option (NextL LS))), liftS (get >>= G) s = liftS (G s.g) s := fun _ => rfl
  rw [eL, eR]
  by_cases hd : s.g.drop = true
  · rw [ite_eq_left hd, ite_eq_left hd]
    refine liftP_bind (fun _ _ => rfl) (fun x s hs => ?_) s hs
    refine liftP_bind (fun _ _ => rfl) (fun _ s hs => ?_) s hs
    rfl
  · rw [ite_eq_right hd, ite_eq_right hd]
    refine liftP_bind (fun s' hs' => ?_) (fun _ s hs => ?_) s hs
    · unfold walkLazyS walkLazy
      exact liftP_bind (lerfGateS_lift l o _)
        (fun _ s hs => walkEntsS_lift (fun o' sur s hs => lerfGateS_lift l o' sur s hs) _ s hs) s' hs'
    · refine liftP_bind (fun _ _ => rfl) (fun x s hs => ?_) s hs
      refine liftP_bind (fun _ _ => rfl) (fun _ s hs => ?_) s hs
      rfl

/-- `lerfS_liftL` at `+lay-of` of `mono` `&` (`layOf`). -/
theorem lerfS_lift (nex : NextL LS) (q r : Nomm) (s : GenSf TM) (hs : NoPart s) :
    lerfS nex q r layOf s = liftS (lerf nex q r layOf) s := lerfS_liftL nex q r layOf s hs

/-! ## The case `%6` toward `%next` -/

section Six

variable {Rp Rq Rr : CGoalL LS → List Nat → CMS TM (NextL LS)}
  {rp rq rr : CGoalL LS → List Nat → CM TM (NextL LS)}

/-- **`sixNextSimpleCS` over runs that are lifted where there is no part is the lifted `sixNextSimpleC`.** -/
theorem sixNextSimpleCS_lift
    (hp : ∀ goal region (s : GenSf TM), NoPart s → Rp goal region s = liftS (rp goal region) s)
    (hq : ∀ goal region (s : GenSf TM), NoPart s → Rq goal region s = liftS (rq goal region) s)
    (hr : ∀ goal region (s : GenSf TM), NoPart s → Rr goal region s = liftS (rr goal region) s)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) (s : GenSf TM) (hs : NoPart s) :
    sixNextSimpleCS Rp Rq Rr laz th region s = liftS (sixNextSimpleC rp rq rr laz th region) s := by
  unfold sixNextSimpleCS sixNextSimpleC
  refine liftP_bind (fun _ _ => rfl) (fun o0 s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun o1 s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun ⟨s0, s1⟩ s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun rid s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun condBefore s hs => ?_) s hs
  refine liftP_bind (hr _ _) (fun nex1 s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun condBetween s hs => ?_) s hs
  refine liftP_bind (hq _ _) (fun nex0 s hs => ?_) s hs
  refine liftP_bind (fun _ _ => rfl) (fun ⟨lazy, yes, nuh⟩ s hs => ?_) s hs
  dsimp only
  exact liftP_bind (hp _ _) (fun nexCond s hs => copyLS_lift nexCond lazy s hs) s hs

/-- **`sixNextLCS` over runs that are lifted where there is no part is the lifted `sixNextLC`.** -/
theorem sixNextLCS_liftL
    (hp : ∀ goal region (s : GenSf TM), NoPart s → Rp goal region s = liftS (rp goal region) s)
    (hq : ∀ goal region (s : GenSf TM), NoPart s → Rq goal region s = liftS (rq goal region) s)
    (hr : ∀ goal region (s : GenSf TM), NoPart s → Rr goal region s = liftS (rr goal region) s)
    (q r : Nomm) (laz : Lazy LS) (th : Jmp) (region : List Nat) (lay : Nomm → Lay → Option Lay) (s : GenSf TM)
    (hs : NoPart s) :
    sixNextLCS Rp Rq Rr q r laz th region lay s = liftS (sixNextLC rp rq rr q r laz th region lay) s := by
  unfold sixNextLCS sixNextLC
  by_cases hn : (!(noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS))) = true
  · rw [ite_eq_left hn, ite_eq_left hn]
    refine liftP_bind (lerfS_liftL _ q r lay) (fun ler s hs => ?_) s hs
    cases ler with
    | some n => exact sixNextSimpleCS_lift hp hq hr _ _ _ s hs
    | none =>
      exact liftP_bind (kerfS_lift _) (fun ⟨out, pro⟩ s hs => sixNextSimpleCS_lift hp hq hr _ _ _ s hs) s hs
  · rw [ite_eq_right hn, ite_eq_right hn]
    exact sixNextSimpleCS_lift hp hq hr _ _ _ s hs

/-- `sixNextLCS_liftL` at `+lay-of` of `mono` `&` (`layOf`). -/
theorem sixNextLCS_lift
    (hp : ∀ goal region (s : GenSf TM), NoPart s → Rp goal region s = liftS (rp goal region) s)
    (hq : ∀ goal region (s : GenSf TM), NoPart s → Rq goal region s = liftS (rq goal region) s)
    (hr : ∀ goal region (s : GenSf TM), NoPart s → Rr goal region s = liftS (rr goal region) s)
    (q r : Nomm) (laz : Lazy LS) (th : Jmp) (region : List Nat) (s : GenSf TM) (hs : NoPart s) :
    sixNextLCS Rp Rq Rr q r laz th region layOf s = liftS (sixNextLC rp rq rr q r laz th region layOf) s :=
  sixNextLCS_liftL hp hq hr q r laz th region layOf s hs

end Six

end Formalization.SkaModel.Total
