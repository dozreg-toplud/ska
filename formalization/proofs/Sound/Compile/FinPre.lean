import proofs.Sound.Compile.FinOpen
import proofs.Sound.Run.LaxOpen
import proofs.Sound.Run.RunNormLook

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The fold of the pre-record invariant over `+coerce-lazy`

`PreR mine need s3 P` and `TriesAll s3` at the state behind `+coerce-lazy`, from the ENTRY invariant `WalkIn` at the
state in front of it (behind `+shape-collapse`), by the steps of `proofs/Sound/Run/RunSoftPre.lean`:
`preR_softAsk` at the two ask sites, `preR_front` at a `%mov r d` put in front of the block of a bond,
`preR_opsFree` at the ops put in front of a block that is no block of a bond, `preR_grow` where only `re-gen`
grows (`+sure-require-look`, `+kern-need`).

* Section 1: the registers of the ops of `+kern-need` (`kernLoop_regs`).
* Section 2: the CHECKED walk `coerceLazyLT`: the model `coerceLazyLS` with ONE check, (TRIES-ANY-RE) of every
  open call behind each ask (`softAskT`).  It gives the state of the model (`coerceLazyLT_model`).  "`TriesAt` at
  the asks" is the hypothesis that the checked walk does not fail.  (`+sure-require-look` keeps "no `%lax`",
  `sureRequireLook_noLax`, so "no `%lax` at a soft label" is a field of the entry invariant, `EntOK.nolax`.)
* Section 3: the invariant of the walk (`WI`), what a step keeps (`WExt`), and the four steps.
* Section 4: the loop `sure-loop` at a soft label and at a block, one entry, the fold (`walk_fold`) from the entry
  invariant `WalkIn`.

* Section 5: the theorem `fin_of_walk` on the entry invariant. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

/-! ## 1. The registers of the ops of `+kern-need`

`KernRegs`, `kernBoth_regs`, `kernLoop_regs`, `kernNeed_regs` are in `proofs/Sound/Run/RunUse.lean`: the law of
`+meet` reads them. -/

/- That `+sure-require-look` keeps no `%lax` (`noLax_isLax`, `nolax_split3`, `noLax_consNeed`, `nolax_wrapN`,
`lookPath_nolax`, `lookFold_noLax`, `sureRequireLook_noLax`) is section 1 of `proofs/Sound/Run/RunNormLook.lean` (the
walk of `+run` reads it too). -/

/-! ## 2. The checked walk -/

theorem bindS_mk {α β : Type} {x : CMS TM α} {f : α → CMS TM β} {s s1 : GenSf TM} {a : α} {r : β × GenSf TM}
    (h1 : x s = some (a, s1)) (h2 : f a s1 = some r) : (x >>= f) s = some r := by
  show (x s).bind (fun p => f p.1 p.2) = some r
  rw [h1]; exact h2

theorem crashS_ne {α : Type} {s : GenSf TM} {r : α × GenSf TM} (h : (crashS : CMS TM α) s = some r) : False := by
  cases h

theorem pureS_some {α : Type} {a b : α} {s s' : GenSf TM} (h : (pure a : CMS TM α) s = some (b, s')) :
    b = a ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

open Classical in
/-- A check of the state: nothing when it holds, a failure when it does not. -/
noncomputable def checkS (C : GenSf TM → Prop) : CMS TM Unit := fun s => if C s then some ((), s) else none

theorem checkS_some {C : GenSf TM → Prop} {s s' : GenSf TM} (h : checkS C s = some ((), s')) : s' = s ∧ C s := by
  unfold checkS at h
  by_cases hc : C s
  · rw [ite_eq_left hc] at h; cases h; exact ⟨rfl, hc⟩
  · rw [ite_eq_right hc] at h; cases h

/-- `+soft-ask` with the check of (TRIES-ANY-RE) of every open call behind it. -/
noncomputable def softAskT (l src : Nat) (ned : Need) (x : Nat) : CMS TM Unit := do
  softAsk l src ned x
  checkS TriesAll

theorem softAskT_some {l src x : Nat} {ned : Need} {s s' : GenSf TM} (h : softAskT l src ned x s = some ((), s')) :
    softAsk l src ned x s = some ((), s') ∧ TriesAll s' := by
  obtain ⟨u, s1, h1, h2⟩ := bindS_some h
  obtain ⟨rfl, hT⟩ := checkS_some h2
  exact ⟨h1, hT⟩

/-- `sureNoneS` with the checked ask. -/
noncomputable def sureNoneT (o : Nat) (sof : Option SoftPart) (up : Option (Nat × Nat × Nat)) (tgt : Need) :
    CMS TM Unit :=
  if tgt = Need.none then pure () else
  match up with
  | Option.none => crashS
  | some (r, a, pos) =>
    match sof with
    | some _ => softAskT o r (fromPath tgt a) pos
    | Option.none => liftS (do let ops ← kernNeed r (fromPath tgt a); addOps o ops)

/-- `sureLoopS` with the checked ask. -/
noncomputable def sureLoopT (o blk : Nat) (sof : Option SoftPart) :
    Option (Nat × Nat × Nat) → Nat → Need → Need → CMS TM Unit
  | up, _, Need.none, tgt => sureNoneT o sof up tgt
  | _, _, Need.lax _ _ _ _, _ => crashS
  | _, x, Need.this r, tgt =>
      match sof with
      | some _ => softAskT o r tgt x
      | Option.none => liftS (do let ops ← kernNeed r tgt; addOps o ops)
  | up, x, Need.pair p q, tgt =>
      match tgt with
      | Need.none => pure ()
      | Need.lax g r th tt => do
          liftS (addOps blk (laxPartsOps g r))
          sureLoopT o blk sof (upDownS up 2) (xDown sof x 2) p th
          sureLoopT o blk sof (upDownS up 3) (xDown sof x 3) q tt
      | Need.pair tp tq => do
          sureLoopT o blk sof (upDownS up 2) (xDown sof x 2) p tp
          sureLoopT o blk sof (upDownS up 3) (xDown sof x 3) q tq
      | _ => sureNoneT o sof up tgt
  | _, x, Need.both r h t, tgt =>
      match tgt with
      | Need.none => pure ()
      | Need.this d => if r = d then crashS else liftS (addOps blk [Pole.mov r d])
      | Need.lax g d th tt => liftS (addOps blk (laxWholeOps r g d th tt))
      | Need.pair tp tq =>
          if askWhole sof h t tp tq then softAskT o r (Need.pair tp tq) x else do
          sureLoopT o blk sof (some (r, 2, x)) (xDown sof x 2) h tp
          sureLoopT o blk sof (some (r, 3, x)) (xDown sof x 3) t tq
      | Need.both d th tt =>
          if r = d then crashS else
          if askWhole sof h t th tt then softAskT o r (Need.both d th tt) x else do
            liftS (addOps blk [Pole.mov r d])
            sureLoopT o blk sof (some (r, 2, x)) (xDown sof x 2) h th
            sureLoopT o blk sof (some (r, 3, x)) (xDown sof x 3) t tt

/-- **`+coerce-sure`, checked**: `coerceLazyS` with the checked ask. -/
noncomputable def coerceLazyT (ned : Need) (o : Nat) (sur : Sure LS) (less : Cape) :
    CMS TM (Need × List Pole) := do
  let sof ← sofpGet o
  let sane ← (match sof with
    | Option.none => pure true
    | some _ => softSane o sur : CMS TM Bool)
  if !sane then crashS else do
  let blk := match sof with
    | Option.none => o
    | some p => p.o
  let lok ← liftS (fun g => (coerceLok sur.lok less ned).map fun l => (l, g) : CM TM LS)
  let (opn, pre) := laxOpen ned sur.ned (looks lok)
  let (tgt, lop) ← liftS (sureRequireLook ⟨opn, lok⟩)
  let lop := pre ++ lop
  if sof.isSome && !lop.isEmpty then crashS else do
  liftS (addOps blk lop)
  let (bot, kon) ← liftS (wholePre ned tgt [])
  sureLoopT o blk sof Option.none 1 bot tgt
  coerceKon sof ned bot kon

/-- The gate of the walk over the entries, checked: `coerceEntS` with the checked `+coerce-sure`. -/
noncomputable def coerceEntT (ned : Need) (less : Cape) (o : Nat) (sur : Sure LS) : CMS TM Unit := do
  let (_, kon) ← coerceLazyT ned o sur less
  konAdd o kon

/-- **`+coerce-lazy`, checked.** -/
noncomputable def coerceLazyLT (ned : Need) (less : Cape) (o : Nat) (laz : Lazy LS) : CMS TM Unit := do
  let (ned1, kon) ← coerceLazyT ned o laz.sure less
  walkEntsS (coerceEntT ned1 less) laz.ents
  konAdd o kon

theorem softAskT_model {l src x : Nat} {ned : Need} {s s' : GenSf TM} (h : softAskT l src ned x s = some ((), s')) :
    softAsk l src ned x s = some ((), s') := (softAskT_some h).1

theorem sureNoneT_model {o : Nat} {sof : Option SoftPart} {up : Option (Nat × Nat × Nat)} {tgt : Need}
    {s s' : GenSf TM} (h : sureNoneT o sof up tgt s = some ((), s')) : sureNoneS o sof up tgt s = some ((), s') := by
  unfold sureNoneT at h
  unfold sureNoneS
  by_cases ht : tgt = Need.none
  · rw [ite_eq_left ht] at h ⊢; exact h
  · rw [ite_eq_right ht] at h ⊢
    cases up with
    | none => exact h
    | some u =>
      obtain ⟨r, a, pos⟩ := u
      cases sof with
      | none => exact h
      | some p => exact softAskT_model h

theorem sureLoopT_model (o blk : Nat) (sof : Option SoftPart) : ∀ (nd : Need) (up : Option (Nat × Nat × Nat))
    (x : Nat) (tgt : Need) (s s' : GenSf TM), sureLoopT o blk sof up x nd tgt s = some ((), s') →
    sureLoopS o blk sof up x nd tgt s = some ((), s')
  | Need.none, up, x, tgt, s, s', h => by
    simp only [sureLoopT] at h
    simp only [sureLoopS]
    exact sureNoneT_model h
  | Need.lax _ _ _ _, up, x, tgt, s, s', h => by
    simp only [sureLoopT] at h
    exact (crashS_ne h).elim
  | Need.this r, up, x, tgt, s, s', h => by
    simp only [sureLoopT] at h
    simp only [sureLoopS]
    cases sof with
    | none => exact h
    | some p => exact softAskT_model h
  | Need.pair p q, up, x, tgt, s, s', h => by
    cases tgt with
    | none => simp only [sureLoopT] at h; simp only [sureLoopS]; exact h
    | this d => simp only [sureLoopT] at h; simp only [sureLoopS]; exact sureNoneT_model h
    | both d th tt => simp only [sureLoopT] at h; simp only [sureLoopS]; exact sureNoneT_model h
    | pair tp tq =>
      simp only [sureLoopT] at h
      simp only [sureLoopS]
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      exact bindS_mk (sureLoopT_model o blk sof p _ _ tp s s1 h1) (sureLoopT_model o blk sof q _ _ tq s1 s' h2)
    | lax g r th tt =>
      simp only [sureLoopT] at h
      simp only [sureLoopS]
      obtain ⟨u0, s0, h0, h⟩ := bindS_some h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      exact bindS_mk h0 (bindS_mk (sureLoopT_model o blk sof p _ _ th s0 s1 h1)
        (sureLoopT_model o blk sof q _ _ tt s1 s' h2))
  | Need.both r hh t, up, x, tgt, s, s', h => by
    cases tgt with
    | none => simp only [sureLoopT] at h; simp only [sureLoopS]; exact h
    | this d => simp only [sureLoopT] at h; simp only [sureLoopS]; exact h
    | lax g d th tt => simp only [sureLoopT] at h; simp only [sureLoopS]; exact h
    | pair tp tq =>
      simp only [sureLoopT] at h
      simp only [sureLoopS]
      by_cases haw : askWhole sof hh t tp tq = true
      · rw [ite_eq_left haw] at h ⊢; exact softAskT_model h
      rw [ite_eq_right haw] at h ⊢
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      exact bindS_mk (sureLoopT_model o blk sof hh _ _ tp s s1 h1) (sureLoopT_model o blk sof t _ _ tq s1 s' h2)
    | both d th tt =>
      simp only [sureLoopT] at h
      simp only [sureLoopS]
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h ⊢
        by_cases haw : askWhole sof hh t th tt = true
        · rw [ite_eq_left haw] at h ⊢; exact softAskT_model h
        rw [ite_eq_right haw] at h ⊢
        obtain ⟨u0, s0, h0, h⟩ := bindS_some h
        obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
        exact bindS_mk h0 (bindS_mk (sureLoopT_model o blk sof hh _ _ th s0 s1 h1)
          (sureLoopT_model o blk sof t _ _ tt s1 s' h2))

/-- The parts of a run of the checked `+coerce-sure`. -/
theorem coerceLazyT_parts {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    {r : Need × List Pole} (h : coerceLazyT ned o sur less s = some (r, s')) :
    ∃ (lok : LS) (opn : Need) (pre : List Pole) (tgt : Need) (lop : List Pole) (g1 : Gen TM) (s2 : GenSf TM)
      (bot : Need) (kon : List Pole) (g3 : Gen TM) (s4 : GenSf TM),
      (∀ p, HoonMap.get s.sofp o = some p → softSane o sur s = some (true, s)) ∧
      coerceLok sur.lok less ned = some lok ∧
      laxOpen ned sur.ned (looks lok) = (opn, pre) ∧
      sureRequireLook ⟨opn, lok⟩ s.g = some ((tgt, lop), g1) ∧
      ((HoonMap.get s.sofp o).isSome = true → pre ++ lop = []) ∧
      liftS (addOps (match HoonMap.get s.sofp o with | Option.none => o | some p => p.o) (pre ++ lop))
        ⟨g1, s.soft, s.sofp⟩ = some ((), s2) ∧
      wholePre ned tgt [] s2.g = some ((bot, kon), g3) ∧
      sureLoopT o (match HoonMap.get s.sofp o with | Option.none => o | some p => p.o) (HoonMap.get s.sofp o)
        Option.none 1 bot tgt ⟨g3, s2.soft, s2.sofp⟩ = some ((), s4) ∧
      coerceKon (HoonMap.get s.sofp o) ned bot kon s4 = some (r, s') := by
  unfold coerceLazyT at h
  obtain ⟨sof, s0, h0, h⟩ := bindS_some h
  have h0' : some (HoonMap.get s.sofp o, s) = some (sof, s0) := h0
  cases h0'
  obtain ⟨sane, s0, h0, h⟩ := bindS_some h
  cases sane with
  | false => rw [ite_eq_left (by rfl)] at h; exact (crashS_ne h).elim
  | true =>
    have hs0 : s0 = s ∧ ∀ p, HoonMap.get s.sofp o = some p → softSane o sur s = some (true, s) := by
      cases hp : HoonMap.get s.sofp o with
      | none => rw [hp] at h0; exact ⟨(pureS_some h0).2, fun p hp' => nomatch hp'⟩
      | some p =>
        rw [hp] at h0
        have h0' : softSane o sur s = some (true, s0) := h0
        have : s0 = s := by
          unfold softSane at h0'
          rw [hp] at h0'
          simp only [Option.bind_some] at h0'
          cases hl : softLook p sur.lok with
          | none => rw [hl] at h0'; cases h0'
          | some b => rw [hl] at h0'; cases h0'; rfl
        subst this
        exact ⟨rfl, fun _ _ => h0'⟩
    obtain ⟨rfl, hsane⟩ := hs0
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨lok, s1, h1, h⟩ := bindS_some h
    obtain ⟨g1, h1', rfl⟩ := liftS_some h1
    cases hl : coerceLok sur.lok less ned with
    | none => rw [hl] at h1'; cases h1'
    | some lok0 =>
      rw [hl] at h1'
      cases h1'
      cases hop : laxOpen ned sur.ned (looks lok) with
      | mk opn pre =>
      try dsimp only at h
      rw [hop] at h
      dsimp only at h
      obtain ⟨tl, s2, h2, h⟩ := bindS_some h
      obtain ⟨tgt, lop⟩ := tl
      obtain ⟨g2, h2', rfl⟩ := liftS_some h2
      dsimp only at h
      by_cases hc1 : ((HoonMap.get s0.sofp o).isSome && !(pre ++ lop).isEmpty) = true
      · rw [ite_eq_left hc1] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hc1] at h
        obtain ⟨u3, s3, h3, h⟩ := bindS_some h
        obtain ⟨bk, s4, h4, h⟩ := bindS_some h
        obtain ⟨bot, kon⟩ := bk
        obtain ⟨g3, h4', rfl⟩ := liftS_some h4
        try dsimp only at h
        obtain ⟨u5, s5, h5, h⟩ := bindS_some h
        refine ⟨lok, opn, pre, tgt, lop, g2, s3, bot, kon, g3, s5, hsane, rfl, hop, h2', fun hsome => ?_, h3, h4',
          h5, h⟩
        rw [hsome] at hc1
        simp only [Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hc1
        exact List.isEmpty_iff.1 hc1

/-- The checked `+coerce-sure` gives the state of the model. -/
theorem coerceLazyT_model {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    {r : Need × List Pole} (h : coerceLazyT ned o sur less s = some (r, s')) :
    coerceLazyS ned o sur less s = some (r, s') := by
  obtain ⟨lok, opn, pre, tgt, lop, g1, s2, bot, kon, g3, s4, hsane, hlok, hop, hsrl, hsoft, hadd, hwp, hloop,
    hkon⟩ := coerceLazyT_parts h
  unfold coerceLazyS
  refine bindS_mk (a := HoonMap.get s.sofp o) (s1 := s) rfl ?_
  have hs : (match HoonMap.get s.sofp o with
      | Option.none => pure true
      | some _ => softSane o sur : CMS TM Bool) s = some (true, s) := by
    cases hp : HoonMap.get s.sofp o with
    | none => rfl
    | some p => exact hsane p hp
  refine bindS_mk hs ?_
  rw [ite_eq_right (by simp)]
  refine bindS_mk (a := lok) (s1 := s) (by show liftS _ s = _; unfold liftS; rw [hlok]; rfl) ?_
  rw [hop]
  dsimp only
  refine bindS_mk (a := (tgt, lop)) (s1 := ⟨g1, s.soft, s.sofp⟩) (by unfold liftS; rw [hsrl]; rfl) ?_
  dsimp only
  rw [ite_eq_right (by
    cases hp : HoonMap.get s.sofp o with
    | none => simp
    | some p => have := hsoft (by rw [hp]; rfl); rw [this]; simp)]
  refine bindS_mk hadd ?_
  refine bindS_mk (a := (bot, kon)) (s1 := ⟨g3, s2.soft, s2.sofp⟩) (by unfold liftS; rw [hwp]; rfl) ?_
  dsimp only
  exact bindS_mk (sureLoopT_model _ _ _ _ _ _ _ _ _ hloop) hkon

/-- The checked gate of an entry gives the state of the model. -/
theorem coerceEntT_model {ned : Need} {less : Cape} {o : Nat} {sur : Sure LS} {s s' : GenSf TM}
    (h : coerceEntT ned less o sur s = some ((), s')) : coerceEntS ned less o sur s = some ((), s') := by
  unfold coerceEntT at h
  unfold coerceEntS
  obtain ⟨r, s1, h1, h2⟩ := bindS_some h
  exact bindS_mk (coerceLazyT_model h1) h2

theorem walkEntsT_model {ned : Need} {less : Cape} : ∀ (L : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (coerceEntT ned less) L s = some ((), s') →
    walkEntsS (coerceEntS ned less) L s = some ((), s')
  | [], s, s', h => h
  | e :: rest, s, s', h => by
    simp only [walkEntsS] at h ⊢
    obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
    exact bindS_mk (coerceEntT_model h1) (walkEntsT_model rest s1 s' h2)

/-- **The checked walk gives the state of the model.** -/
theorem coerceLazyLT_model {ned : Need} {less : Cape} {o : Nat} {laz : Lazy LS} {s s' : GenSf TM}
    (h : coerceLazyLT ned less o laz s = some ((), s')) : coerceLazyLS ned less o laz s = some ((), s') := by
  unfold coerceLazyLT at h
  unfold coerceLazyLS
  obtain ⟨r, s1, h1, h⟩ := bindS_some h
  obtain ⟨ned1, kon⟩ := r
  try dsimp only at h
  obtain ⟨u2, s2, h2, h3⟩ := bindS_some h
  refine bindS_mk (coerceLazyT_model h1) ?_
  dsimp only
  exact bindS_mk (walkEntsT_model _ s1 s2 h2) h3

/-! ## 3. The invariant of the walk and its steps -/

variable {mine : Rets} {need : Bell → Option NeedOrd}

/-- **The invariant of the walk**: the pre-record invariant with the pending registers `P`, (TRIES-ANY-RE) of
every open call, and every pending register is below `re-gen`. -/
structure WI (mine : Rets) (need : Bell → Option NeedOrd) (s : GenSf TM) (P : Nat → Nat → Prop) : Prop where
  pre : PreR mine need s P
  tries : TriesAll s
  plt : ∀ o r, P o r → r < s.g.re

theorem WI.shrink {s : GenSf TM} {P P' : Nat → Nat → Prop} (h : WI mine need s P) (hP : ∀ o r, P' o r → P o r) :
    WI mine need s P' :=
  ⟨h.pre.mono hP, h.tries, fun o r hr => h.plt o r (hP o r hr)⟩

/-- The pending registers without those of `N` at the call `o`. -/
def cut (P : Nat → Nat → Prop) (o : Nat) (N : List Nat) : Nat → Nat → Prop :=
  fun o' r => P o' r ∧ ¬ (o' = o ∧ r ∈ N)

/-- The block `x` is no plain block, no `last` block and no epilogue of an open call. -/
def NoPE (s : GenSf TM) (x : Nat) : Prop :=
  ∀ o2 e2, HoonMap.get s.soft o2 = some e2 →
    e2.plain ≠ x ∧ e2.last ≠ x ∧ ∀ ep body, e2.kin = 2 → e2.epil = some (ep, body) → ep ≠ x

/-- The register `y`, read through the proxies, is no recorded and no pending need register of the call `e2` at
`o2`, and no op of the block of its bond defines it. -/
def FreeOf (s : GenSf TM) (P : Nat → Nat → Prop) (o2 : Nat) (e2 : SoftCall) (y : Nat) : Prop :=
  ¬ NdP P o2 e2 (unproxy s.g.cond y) ∧ ∀ bO2, HoonMap.get s.g.blocks o2 = some bO2 →
    unproxy s.g.cond y ∉ (bO2.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst

/-- `y` is below `re-gen` and free of every open call. -/
def FreeAll (s : GenSf TM) (P : Nat → Nat → Prop) (y : Nat) : Prop :=
  y < s.g.re ∧ ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → FreeOf s P o2 e2 y

/-- `y` is below `re-gen` and free of every open call that reaches the block `x` from its `out`. -/
def FreeAt (s : GenSf TM) (P : Nat → Nat → Prop) (x y : Nat) : Prop :=
  y < s.g.re ∧ ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ x → e2.kin ≠ 1 → Reach s e2.out x →
    FreeOf s P o2 e2 y

theorem FreeAll.loc {s : GenSf TM} {P : Nat → Nat → Prop} {y : Nat} (h : FreeAll s P y) (x : Nat) :
    FreeAt s P x y :=
  ⟨h.1, fun o2 e2 h2 _ _ _ => h.2 o2 e2 h2⟩

/-- What a step of the walk keeps. -/
structure WExt (s : GenSf TM) (P : Nat → Nat → Prop) (s' : GenSf TM) (P' : Nat → Nat → Prop) : Prop where
  sofp : s'.sofp = s.sofp
  re : s.g.re ≤ s'.g.re
  bo : s.g.bo ≤ s'.g.bo
  cond : s'.g.cond = s.g.cond
  softN : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none
  fins : ∀ x b', HoonMap.get (unpM s'.g) x = some b' → ∃ b, HoonMap.get (unpM s.g) x = some b ∧ b'.fin = b.fin
  calls : ∀ o2 e2', HoonMap.get s'.soft o2 = some e2' → ∃ e2, HoonMap.get s.soft o2 = some e2 ∧
    e2'.kin = e2.kin ∧ e2'.out = e2.out ∧ e2'.plain = e2.plain ∧ e2'.aux = e2.aux ∧ e2'.last = e2.last
  nope : ∀ x, NoPE s x → NoPE s' x
  all : ∀ y, FreeAll s P y → FreeAll s' P' y
  loc : ∀ x y, FreeAt s P x y → FreeAt s' P' x y

theorem WExt.refl (s : GenSf TM) (P : Nat → Nat → Prop) : WExt s P s P :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _, rfl, fun _ h => h, fun _ b' h => ⟨b', h, rfl⟩,
    fun _ e h => ⟨e, h, rfl, rfl, rfl, rfl, rfl⟩, fun _ h => h, fun _ h => h, fun _ _ h => h⟩

theorem WExt.trans {s s1 s2 : GenSf TM} {P P1 P2 : Nat → Nat → Prop} (h1 : WExt s P s1 P1) (h2 : WExt s1 P1 s2 P2) :
    WExt s P s2 P2 :=
  ⟨h2.sofp.trans h1.sofp, Nat.le_trans h1.re h2.re, Nat.le_trans h1.bo h2.bo, h2.cond.trans h1.cond,
    fun x h => h2.softN x (h1.softN x h),
    fun x b2 hb2 => by
      obtain ⟨b1, hb1, e1⟩ := h2.fins x b2 hb2
      obtain ⟨b0, hb0, e0⟩ := h1.fins x b1 hb1
      exact ⟨b0, hb0, e1.trans e0⟩,
    fun o2 e2 he2 => by
      obtain ⟨e1, he1, a1, a2, a3, a4, a5⟩ := h2.calls o2 e2 he2
      obtain ⟨e0, he0, c1, c2, c3, c4, c5⟩ := h1.calls o2 e1 he1
      exact ⟨e0, he0, a1.trans c1, a2.trans c2, a3.trans c3, a4.trans c4, a5.trans c5⟩,
    fun x h => h2.nope x (h1.nope x h), fun y h => h2.all y (h1.all y h), fun x y h => h2.loc x y (h1.loc x y h)⟩

theorem FreeOf.shrink {s : GenSf TM} {P P' : Nat → Nat → Prop} {o2 : Nat} {e2 : SoftCall} {y : Nat}
    (h : FreeOf s P o2 e2 y) (hP : ∀ o r, P' o r → P o r) : FreeOf s P' o2 e2 y :=
  ⟨fun hn => h.1 (NdP.mono hP hn), h.2⟩

theorem WExt.shrink {s s' : GenSf TM} {P P' P'' : Nat → Nat → Prop} (h : WExt s P s' P')
    (hP : ∀ o r, P'' o r → P' o r) : WExt s P s' P'' :=
  ⟨h.sofp, h.re, h.bo, h.cond, h.softN, h.fins, h.calls, h.nope,
    fun y hy => ⟨(h.all y hy).1, fun o2 e2 h2 => ((h.all y hy).2 o2 e2 h2).shrink hP⟩,
    fun x y hy => ⟨(h.loc x y hy).1, fun o2 e2 h2 a b c => ((h.loc x y hy).2 o2 e2 h2 a b c).shrink hP⟩⟩

/-- `WExt` from what the step does to each open call. -/
theorem WExt.ofCalls {s s' : GenSf TM} {P P' : Nat → Nat → Prop} (hsofp : s'.sofp = s.sofp)
    (hre : s.g.re ≤ s'.g.re) (hbo : s.g.bo ≤ s'.g.bo) (hcond : s'.g.cond = s.g.cond)
    (hsoftN : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none)
    (hcall : ∀ o2 e2', HoonMap.get s'.soft o2 = some e2' → ∃ e2, HoonMap.get s.soft o2 = some e2 ∧
      e2'.kin = e2.kin ∧ e2'.out = e2.out ∧ e2'.plain = e2.plain ∧ e2'.aux = e2.aux ∧ e2'.last = e2.last ∧
      ∀ y, y < s.g.re → FreeOf s P o2 e2 y → FreeOf s' P' o2 e2' y)
    (hfins : ∀ x b', HoonMap.get (unpM s'.g) x = some b' → ∃ b, HoonMap.get (unpM s.g) x = some b ∧ b'.fin = b.fin) :
    WExt s P s' P' := by
  have hreach : ∀ a x, Reach s' a x → Reach s a x := fun a x hr =>
    Reach.frame (s := s) (s' := s') hfins (fun z c' hc' => by
      obtain ⟨e2, h2, ek, eo, _⟩ := hcall z c' hc'
      exact ⟨e2, h2, eo, ek⟩) hr
  refine ⟨hsofp, hre, hbo, hcond, hsoftN, hfins, fun o2 e2' h2' => ?_, fun x hx o2 e2' h2' => ?_,
    fun y hy => ⟨Nat.lt_of_lt_of_le hy.1 hre,
    fun o2 e2' h2' => ?_⟩, fun x y hy => ⟨Nat.lt_of_lt_of_le hy.1 hre, fun o2 e2' h2' hne hk hr => ?_⟩⟩
  · obtain ⟨e2, h2, ek, eo, ep, ea, el, _⟩ := hcall o2 e2' h2'
    exact ⟨e2, h2, ek, eo, ep, ea, el⟩
  · obtain ⟨e2, h2, ek, eo, ep, ea, el, _⟩ := hcall o2 e2' h2'
    rw [ek, ep, el]
    exact hx o2 e2 h2
  · obtain ⟨e2, h2, ek, eo, ep, ea, el, hf⟩ := hcall o2 e2' h2'
    exact hf y hy.1 (hy.2 o2 e2 h2)
  · obtain ⟨e2, h2, ek, eo, ep, ea, el, hf⟩ := hcall o2 e2' h2'
    exact hf y hy.1 (hy.2 o2 e2 h2 hne (by rw [← ek]; exact hk) (by rw [← eo]; exact hreach _ _ hr))

/-- **The step at an ask.** -/
theorem step_ask {s s' : GenSf TM} {P : Nat → Nat → Prop} {l src x : Nat} {nd : Need} {p : SoftPart}
    (hW : WI mine need s P) (h : softAskT l src nd x s = some ((), s')) (hp : HoonMap.get s.sofp l = some p)
    (hsrc : FreeAll s P src) (hP : ∀ r ∈ flattenNeed nd, P p.o r) (hnd : (flattenNeed nd).Nodup) :
    WI mine need s' (cut P p.o (flattenNeed nd)) ∧ WExt s P s' (cut P p.o (flattenNeed nd)) := by
  obtain ⟨h1, hT⟩ := softAskT_some h
  obtain ⟨p', node, pre, c, hp', hrel, hc, rfl, hR'⟩ := preR_softAsk hW.pre h1 hsrc.1
    (fun o2 e2 h2 => hsrc.2 o2 e2 h2) (fun p0 hp0 => by rw [hp] at hp0; cases hp0; exact hP) hnd
  have hpp : p = p' := Option.some.inj (hp.symm.trans hp')
  subst hpp
  refine ⟨⟨hR', hT, fun o r hr => hW.plt o r hr.1⟩, WExt.ofCalls rfl (Nat.le_refl _) (Nat.le_refl _) rfl
    (fun x hx => asked_none hc hx) (fun o2 e2' h2' => ?_) (fun x b' hb' => ⟨b', hb', rfl⟩)⟩
  rcases asked_old hc h2' with ⟨rfl, rfl⟩ | ⟨hne, h2⟩
  · refine ⟨c, hc, rfl, rfl, rfl, rfl, rfl, fun y _ hf => ⟨fun hn => hf.1 ?_, hf.2⟩⟩
    exact (ndP_ask (q := (src, nd, node, pre)) hP (Or.inr ⟨rfl, rfl⟩) _).1 hn
  · refine ⟨e2', h2, rfl, rfl, rfl, rfl, rfl, fun y _ hf => ⟨fun hn => hf.1 ?_, hf.2⟩⟩
    exact (ndP_ask (q := (src, nd, node, pre)) (e0 := e2') hP (Or.inl ⟨hne, rfl⟩) _).1 hn

theorem dst_front (u : Nat → Nat) (r d : Nat) (body : List Pole) :
    (((Pole.mov r d :: body).map (renPole u)).filterMap Opt.aliasDst) =
      u d :: (body.map (renPole u)).filterMap Opt.aliasDst := rfl

/-- **The step at a `%mov r d` put in front of the block of a bond.** -/
theorem step_front {s s' : GenSf TM} {P : Nat → Nat → Prop} {o r d : Nat} {e : SoftCall}
    (hW : WI mine need s P) (he : HoonMap.get s.soft o = some e)
    (h : liftS (addOps o [Pole.mov r d]) s = some ((), s')) (hr : FreeAll s P r) (hd : P o d) :
    WI mine need s' (cut P o [d]) ∧ WExt s P s' (cut P o [d]) := by
  obtain ⟨bO, hbO, rfl⟩ := addOps_fronted hW.pre.ok.nodrop h
  have hR := preR_front hW.pre he hbO hd hr.1 (fun o2 e2 h2 _ _ _ => hr.2 o2 e2 h2)
  have hcd : HoonMap.get s.g.cond d = none := (hW.pre.call o e he).nprox d (Or.inr hd)
  have hud : unproxy s.g.cond d = d := unproxy_fix hcd
  refine ⟨⟨hR.mono (fun o' y hy => ⟨hy.1, fun hh => hy.2 ⟨hh.1, by rw [hh.2]; exact List.mem_singleton_self _⟩⟩),
    triesAll_ops hW.tries hbO (fun e' he' p hp y hy q hq hyq => ?_), fun o' y hy => hW.plt o' y hy.1⟩,
    WExt.ofCalls rfl (Nat.le_refl _) (Nat.le_refl _) rfl (fun x hx => hx) (fun o2 e2 h2 => ?_)
      (fun x b' hb' => fronted_fin hbO _ hb')⟩
  · rw [he] at he'
    cases he'
    rw [List.mem_singleton] at hp
    subst hp
    simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · cases hc : HoonMap.get s.g.cond y with
      | none =>
        have hu := unproxy_fix hc
        exact (hr.2 o e he).1 (Or.inl ⟨q, hq, by rw [hu]; exact hyq⟩)
      | some cc =>
        have := (hW.pre.call o e he).nprox y (Or.inl ⟨q, hq, hyq⟩)
        rw [hc] at this
        cases this
    · exact (hW.pre.call o e he).pdisj y hd q hq hyq
  · refine ⟨e2, h2, rfl, rfl, rfl, rfl, rfl, fun y _ hf => ⟨fun hn => hf.1 (NdP.mono (fun _ _ hh => hh.1) hn),
      fun bO2 hb2 => ?_⟩⟩
    have hb2' : HoonMap.get (fronted s o bO [Pole.mov r d]).g.blocks o2 = some bO2 := hb2
    rw [fronted_blk] at hb2'
    by_cases ho : o2 = o
    · rw [ite_eq_left ho] at hb2'
      cases hb2'
      subst ho
      have h2' : HoonMap.get s.soft o2 = some e2 := h2
      rw [he] at h2'
      cases h2'
      show unproxy s.g.cond y ∉ (((Pole.mov r d :: bO.body).map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst)
      rw [dst_front, List.mem_cons, hud]
      rintro (hyd | hin)
      · exact hf.1 (Or.inr (by rw [hyd]; exact hd))
      · exact hf.2 bO hbO hin
    · rw [ite_eq_right ho] at hb2'
      exact hf.2 bO2 hb2'

/-- **The step at ops put in front of a block that is no block of a bond** (or no ops at all). -/
theorem step_ops {s s' : GenSf TM} {P : Nat → Nat → Prop} {x : Nat} {ops : List Pole}
    (hW : WI mine need s P) (h : liftS (addOps x ops) s = some ((), s'))
    (hx : HoonMap.get s.soft x = none ∨ ops = []) (hpe : ops ≠ [] → NoPE s x)
    (hreg : ∀ p ∈ ops, ∀ y ∈ Opt.poleRegs p, FreeAt s P x y) : WI mine need s' P ∧ WExt s P s' P := by
  obtain ⟨bX, hbX, rfl⟩ := addOps_fronted hW.pre.ok.nodrop h
  have hR : PreR mine need (fronted s x bX ops) P := by
    rcases hx with hn | rfl
    · refine preR_opsFree hW.pre hbX (fun p hp y hy => (hreg p hp y hy).1) hn hpe
        (fun o2 e2 h2 hne hk hreach bO2 hb2 p hp y hy => ?_)
      rw [poleRegs_renPole] at hy
      obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
      have hF := hreg p hp y0 hy0
      have hf := hF.2 o2 e2 h2 hne hk hreach
      exact ⟨unproxy_lt hW.pre.ok hF.1, hf.1, hf.2 bO2 hb2⟩
    · exact preR_ops hW.pre hbX (fun p hp => nomatch hp) (fun _ _ hh => hh)
        (fun e he => ⟨fun p hp => (nomatch hp), fun y hy => (nomatch hy)⟩) (fun hh => (hh rfl).elim)
        (fun o2 e2 h2 hne hk hreach bO2 hb2 p hp => nomatch hp)
  refine ⟨⟨hR, triesAll_ops hW.tries hbX (fun e he p hp y hy q hq => ?_), hW.plt⟩,
    WExt.ofCalls rfl (Nat.le_refl _) (Nat.le_refl _) rfl (fun x hx => hx) (fun o2 e2 h2 => ?_)
      (fun z b' hb' => fronted_fin hbX _ hb')⟩
  · rcases hx with hn | rfl
    · rw [hn] at he; cases he
    · cases hp
  · refine ⟨e2, h2, rfl, rfl, rfl, rfl, rfl, fun y _ hf => ⟨hf.1, fun bO2 hb2 => ?_⟩⟩
    have hb2' : HoonMap.get (fronted s x bX ops).g.blocks o2 = some bO2 := hb2
    rw [fronted_blk] at hb2'
    by_cases ho : o2 = x
    · rw [ite_eq_left ho] at hb2'
      cases hb2'
      subst ho
      have h2' : HoonMap.get s.soft o2 = some e2 := h2
      rcases hx with hn | rfl
      · rw [hn] at h2'; cases h2'
      · exact hf.2 bX hbX
    · rw [ite_eq_right ho] at hb2'
      exact hf.2 bO2 hb2'

/-- **The step where only `re-gen` grows**, with the new pending registers `N` of the call `o`. -/
theorem step_grow {s : GenSf TM} {P : Nat → Nat → Prop} {g' : Gen TM} (hW : WI mine need s P)
    (hg : g' = { s.g with re := g'.re }) (hre : s.g.re ≤ g'.re) (o : Nat) (N : List Nat)
    (hN : ∀ r ∈ N, s.g.re ≤ r ∧ r < g'.re) :
    WI mine need ⟨g', s.soft, s.sofp⟩ (fun o' r => P o' r ∨ (o' = o ∧ r ∈ N)) ∧
      WExt s P ⟨g', s.soft, s.sofp⟩ (fun o' r => P o' r ∨ (o' = o ∧ r ∈ N)) := by
  have hbl : g'.blocks = s.g.blocks := by rw [hg]
  have htag : g'.tags = s.g.tags := by rw [hg]
  have hbo : g'.bo = s.g.bo := by rw [hg]
  have hdrop : g'.drop = s.g.drop := by rw [hg]
  have hcond : g'.cond = s.g.cond := by rw [hg]
  have hok := hW.pre.ok
  have hR : PreR mine need ⟨g', s.soft, s.sofp⟩ (fun o' r => P o' r ∨ (o' = o ∧ r ∈ N)) := by
    refine preR_grow (s := s) (s' := ⟨g', s.soft, s.sofp⟩) hW.pre rfl rfl hbl htag hbo hdrop hre
      (fun k _ => by show HoonMap.get g'.cond k = _; rw [hcond]) (fun k c hc hk => ?_) (fun o' r hr => ?_)
    · have hc' : HoonMap.get s.g.cond k = some c := by rw [← hcond]; exact hc
      have := (hok.cond k c hc').1
      omega
    · rcases hr with hr | ⟨rfl, hr⟩
      · exact Or.inl hr
      · refine Or.inr ⟨(hN r hr).1, (hN r hr).2, ?_, fun k c hc => ?_, fun o2 h2 => ?_⟩
        · show HoonMap.get g'.cond r = none
          rw [hcond]
          cases hc : HoonMap.get s.g.cond r with
          | none => rfl
          | some c => have := (hok.cond r c hc).1; have := (hN r hr).1; omega
        · have hc' : HoonMap.get s.g.cond k = some c := by rw [← hcond]; exact hc
          have := (hok.cond k c hc').2
          have := (hN r hr).1
          omega
        · rcases h2 with h2 | ⟨rfl, _⟩
          · have := hW.plt o2 r h2
            have := (hN r hr).1
            omega
          · rfl
  refine ⟨⟨hR, triesAll_grow (s := s) (s' := ⟨g', s.soft, s.sofp⟩) hW.tries rfl hbl hre
      (fun k _ => by show HoonMap.get g'.cond k = _; rw [hcond]), fun o' r hr => ?_⟩,
    WExt.ofCalls rfl hre (Nat.le_of_eq hbo.symm) hcond (fun x hx => hx) (fun o2 e2 h2 => ?_) (fun z b' hb' => ⟨b', ?_, rfl⟩)⟩
  · rcases hr with hr | ⟨_, hr⟩
    · exact Nat.lt_of_lt_of_le (hW.plt o' r hr) hre
    · exact (hN r hr).2
  · refine ⟨e2, h2, rfl, rfl, rfl, rfl, rfl, fun y hy hf => ?_⟩
    unfold FreeOf
    show ¬ NdP _ o2 e2 (unproxy g'.cond y) ∧ ∀ bO2, HoonMap.get g'.blocks o2 = some bO2 →
      unproxy g'.cond y ∉ (bO2.body.map (renPole (unproxy g'.cond))).filterMap Opt.aliasDst
    rw [hcond, hbl]
    refine ⟨fun hn => ?_, hf.2⟩
    rcases hn with hn | hn | ⟨_, hn⟩
    · exact hf.1 (Or.inl hn)
    · exact hf.1 (Or.inr hn)
    · have := unproxy_lt hok hy
      have := (hN _ hn).1
      omega
  · have hb'' : HoonMap.get (unpM g') z = some b' := hb'
    rw [get_unpM, hbl, hcond] at hb''
    rw [get_unpM]
    exact hb''

/-! ## 4. The loop, one entry, the fold -/

theorem flatten_fromPath0 (ned : Need) (a : Nat) : flattenNeed (fromPath ned a) = flattenNeed ned := by
  by_cases h : 1 ≤ a
  · exact flatten_fromPath ned a h
  · have : a = 0 := by omega
    subst this
    rw [fromPath]; simp

theorem upDown_src {up : Option (Nat × Nat × Nat)} {k r a pos : Nat} (h : upDownS up k = some (r, a, pos)) :
    ∃ a0, up = some (r, a0, pos) := by
  cases up with
  | none => cases h
  | some u =>
    obtain ⟨r0, a0, p0⟩ := u
    simp only [upDownS, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, rfl⟩ := h
    exact ⟨a0, rfl⟩

theorem cut_app {P : Nat → Nat → Prop} {o : Nat} {A B : List Nat} :
    ∀ o' r, cut P o (A ++ B) o' r → cut (cut P o A) o B o' r :=
  fun o' r h => ⟨⟨h.1, fun hh => h.2 ⟨hh.1, List.mem_append_left _ hh.2⟩⟩,
    fun hh => h.2 ⟨hh.1, List.mem_append_right _ hh.2⟩⟩

theorem cut_nil {P : Nat → Nat → Prop} {o : Nat} : ∀ o' r, cut P o [] o' r → P o' r := fun _ _ h => h.1

theorem seq_soft {s s1 s' : GenSf TM} {P : Nat → Nat → Prop} {o : Nat} {A B : List Nat}
    (h1 : WI mine need s1 (cut P o A) ∧ WExt s P s1 (cut P o A))
    (h2 : WI mine need s' (cut (cut P o A) o B) ∧ WExt s1 (cut P o A) s' (cut (cut P o A) o B)) :
    WI mine need s' (cut P o (A ++ B)) ∧ WExt s P s' (cut P o (A ++ B)) :=
  ⟨h2.1.shrink cut_app, (h1.2.trans h2.2).shrink cut_app⟩

theorem pend_cut {P : Nat → Nat → Prop} {o : Nat} {A B : List Nat} (hB : ∀ r ∈ B, P o r)
    (hdis : ∀ r ∈ B, r ∉ A) : ∀ r ∈ B, cut P o A o r :=
  fun r hr => ⟨hB r hr, fun hh => hdis r hr hh.2⟩

theorem same_soft {s : GenSf TM} {P : Nat → Nat → Prop} {o : Nat} (hW : WI mine need s P) :
    WI mine need s (cut P o []) ∧ WExt s P s (cut P o []) :=
  ⟨hW.shrink cut_nil, (WExt.refl s P).shrink cut_nil⟩

/-- `sure-loop` at a `%none` part of the input need, at a soft label. -/
theorem none_soft {l : Nat} {p : SoftPart} {up : Option (Nat × Nat × Nat)} {tgt : Need} {s s' : GenSf TM}
    {P : Nat → Nat → Prop} (h : sureNoneT l (some p) up tgt s = some ((), s')) (hW : WI mine need s P)
    (hp : HoonMap.get s.sofp l = some p) (hup : ∀ r a pos, up = some (r, a, pos) → FreeAll s P r)
    (hP : ∀ r ∈ flattenNeed tgt, P p.o r) (hnd : (flattenNeed tgt).Nodup) :
    WI mine need s' (cut P p.o (flattenNeed tgt)) ∧ WExt s P s' (cut P p.o (flattenNeed tgt)) := by
  unfold sureNoneT at h
  by_cases ht : tgt = Need.none
  · rw [ite_eq_left ht] at h
    obtain ⟨_, rfl⟩ := pureS_some h
    subst ht
    exact same_soft hW
  · rw [ite_eq_right ht] at h
    cases up with
    | none => exact (crashS_ne h).elim
    | some u =>
      obtain ⟨r, a, pos⟩ := u
      have := step_ask (need := need) (nd := fromPath tgt a) hW h hp (hup r a pos rfl)
        (by rw [flatten_fromPath0]; exact hP) (by rw [flatten_fromPath0]; exact hnd)
      rw [flatten_fromPath0] at this
      exact this

/-- **`sure-loop` at a soft label**: the registers of the need are asked for or moved into, each once. -/
theorem loop_soft {l : Nat} {p : SoftPart} : ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat) (tgt : Need)
    (s s' : GenSf TM) (P : Nat → Nat → Prop),
    sureLoopT l p.o (some p) up x nd tgt s = some ((), s') → WI mine need s P → HoonMap.get s.sofp l = some p →
    (∀ r ∈ flattenNeed nd, FreeAll s P r) → (∀ r a pos, up = some (r, a, pos) → FreeAll s P r) →
    (∀ r ∈ flattenNeed tgt, P p.o r) → (flattenNeed tgt).Nodup → noLax tgt = true →
    WI mine need s' (cut P p.o (flattenNeed tgt)) ∧ WExt s P s' (cut P p.o (flattenNeed tgt))
  | Need.none, up, x, tgt, s, s', P, h, hW, hp, hned, hup, hP, hnd, hnl => by
    simp only [sureLoopT] at h
    exact none_soft h hW hp hup hP hnd
  | Need.lax _ _ _ _, up, x, tgt, s, s', P, h, hW, hp, hned, hup, hP, hnd, hnl => by
    simp only [sureLoopT] at h
    exact (crashS_ne h).elim
  | Need.this r, up, x, tgt, s, s', P, h, hW, hp, hned, hup, hP, hnd, hnl => by
    simp only [sureLoopT] at h
    exact step_ask hW h hp (hned r (by simp [flattenNeed])) hP hnd
  | Need.pair pp q, up, x, tgt, s, s', P, h, hW, hp, hned, hup, hP, hnd, hnl => by
    cases tgt with
    | none =>
      simp only [sureLoopT] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact same_soft hW
    | this d => simp only [sureLoopT] at h; exact none_soft h hW hp hup hP hnd
    | both d th tt => simp only [sureLoopT] at h; exact none_soft h hW hp hup hP hnd
    | lax g r th tt => simp [noLax] at hnl
    | pair tp tq =>
      simp only [sureLoopT] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      have hnl' : noLax tp = true ∧ noLax tq = true := by simpa [noLax] using hnl
      have hupS : ∀ k r a pos, upDownS up k = some (r, a, pos) → FreeAll s P r := fun k r a pos hu => by
        obtain ⟨a0, rfl⟩ := upDown_src hu
        exact hup r a0 pos rfl
      have A := loop_soft pp (upDownS up 2) _ tp s s1 P h1 hW hp
        (fun r hr => hned r (by simp [flattenNeed, hr])) (hupS 2)
        (fun r hr => hP r (by simp [flattenNeed, hr])) ((List.nodup_append.1 hnd').1) hnl'.1
      have B := loop_soft q (upDownS up 3) _ tq s1 s' _ h2 A.1 (by rw [A.2.sofp]; exact hp)
        (fun r hr => A.2.all r (hned r (by simp [flattenNeed, hr])))
        (fun r a pos hu => A.2.all r (hupS 3 r a pos hu))
        (pend_cut (fun r hr => hP r (by simp [flattenNeed, hr]))
          (fun r hr hA => (List.nodup_append.1 hnd').2.2 r hA r hr rfl))
        ((List.nodup_append.1 hnd').2.1) hnl'.2
      exact seq_soft A B
  | Need.both r hh t, up, x, tgt, s, s', P, h, hW, hp, hned, hup, hP, hnd, hnl => by
    have hr : FreeAll s P r := hned r (by simp [flattenNeed])
    cases tgt with
    | none =>
      simp only [sureLoopT] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact same_soft hW
    | lax g d th tt => simp [noLax] at hnl
    | this d =>
      simp only [sureLoopT] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h
        have hsome := hW.pre.ok.sofp l p hp
        cases he : HoonMap.get s.soft p.o with
        | none => rw [he] at hsome; cases hsome
        | some e => exact step_front hW he h hr (hP d (by simp [flattenNeed]))
    | pair tp tq =>
      simp only [sureLoopT] at h
      by_cases haw : askWhole (some p) hh t tp tq = true
      · rw [ite_eq_left haw] at h
        exact step_ask hW h hp hr hP hnd
      rw [ite_eq_right haw] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have hnd' : (flattenNeed tp ++ flattenNeed tq).Nodup := hnd
      have hnl' : noLax tp = true ∧ noLax tq = true := by simpa [noLax] using hnl
      have A := loop_soft hh (some (r, 2, x)) _ tp s s1 P h1 hW hp
        (fun y hy => hned y (by simp [flattenNeed, hy]))
        (fun r' a pos hu => by cases hu; exact hr)
        (fun y hy => hP y (by simp [flattenNeed, hy])) ((List.nodup_append.1 hnd').1) hnl'.1
      have B := loop_soft t (some (r, 3, x)) _ tq s1 s' _ h2 A.1 (by rw [A.2.sofp]; exact hp)
        (fun y hy => A.2.all y (hned y (by simp [flattenNeed, hy])))
        (fun r' a pos hu => by cases hu; exact A.2.all _ hr)
        (pend_cut (fun y hy => hP y (by simp [flattenNeed, hy]))
          (fun y hy hA => (List.nodup_append.1 hnd').2.2 y hA y hy rfl))
        ((List.nodup_append.1 hnd').2.1) hnl'.2
      exact seq_soft A B
    | both d th tt =>
      simp only [sureLoopT] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h
        by_cases haw : askWhole (some p) hh t th tt = true
        · rw [ite_eq_left haw] at h
          exact step_ask hW h hp hr hP hnd
        rw [ite_eq_right haw] at h
        obtain ⟨u0, s0, h0, h⟩ := bindS_some h
        obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
        have hnd0 : (d :: (flattenNeed th ++ flattenNeed tt)).Nodup := hnd
        have hnd' : (flattenNeed th ++ flattenNeed tt).Nodup := (List.nodup_cons.1 hnd0).2
        have hdn : d ∉ flattenNeed th ++ flattenNeed tt := (List.nodup_cons.1 hnd0).1
        have hnl' : noLax th = true ∧ noLax tt = true := by simpa [noLax] using hnl
        have hsome := hW.pre.ok.sofp l p hp
        cases he : HoonMap.get s.soft p.o with
        | none => rw [he] at hsome; cases hsome
        | some e =>
          have F := step_front hW he h0 hr (hP d (by simp [flattenNeed]))
          have hp0 : HoonMap.get s0.sofp l = some p := by rw [F.2.sofp]; exact hp
          have A := loop_soft hh (some (r, 2, x)) _ th s0 s1 _ h1 F.1 hp0
            (fun y hy => F.2.all y (hned y (by simp [flattenNeed, hy])))
            (fun r' a pos hu => by cases hu; exact F.2.all _ hr)
            (pend_cut (fun y hy => hP y (by simp [flattenNeed, hy]))
              (fun y hy hA => hdn (by rw [List.mem_singleton] at hA; subst hA; exact List.mem_append_left _ hy)))
            ((List.nodup_append.1 hnd').1) hnl'.1
          have hp1 : HoonMap.get s1.sofp l = some p := by rw [A.2.sofp]; exact hp0
          have B := loop_soft t (some (r, 3, x)) _ tt s1 s' _ h2 A.1 hp1
            (fun y hy => A.2.all y (F.2.all y (hned y (by simp [flattenNeed, hy]))))
            (fun r' a pos hu => by cases hu; exact A.2.all _ (F.2.all _ hr))
            (pend_cut (pend_cut (fun y hy => hP y (by simp [flattenNeed, hy]))
                (fun y hy hA => hdn (by rw [List.mem_singleton] at hA; subst hA; exact List.mem_append_right _ hy)))
              (fun y hy hA => (List.nodup_append.1 hnd').2.2 y hA y hy rfl))
            ((List.nodup_append.1 hnd').2.1) hnl'.2
          have AB := seq_soft A B
          have := seq_soft (A := [d]) F AB
          exact this

/-- A register made by a step that only raised `re-gen` is free of every open call. -/
theorem freeAll_new {s : GenSf TM} {P : Nat → Nat → Prop} {g' : Gen TM} (hW : WI mine need s P)
    (hg : g' = { s.g with re := g'.re }) {y : Nat} (hy1 : s.g.re ≤ y) (hy2 : y < g'.re) :
    FreeAll ⟨g', s.soft, s.sofp⟩ P y := by
  have hbl : g'.blocks = s.g.blocks := by rw [hg]
  have hcond : g'.cond = s.g.cond := by rw [hg]
  have hok := hW.pre.ok
  refine ⟨hy2, fun o2 e2 h2 => ?_⟩
  unfold FreeOf
  show ¬ NdP P o2 e2 (unproxy g'.cond y) ∧ ∀ bO2, HoonMap.get g'.blocks o2 = some bO2 →
    unproxy g'.cond y ∉ (bO2.body.map (renPole (unproxy g'.cond))).filterMap Opt.aliasDst
  rw [hcond, hbl, unproxy_ge hok hy1]
  refine ⟨fun hn => ?_, fun bO2 hb2 hin => ?_⟩
  · rcases hn with ⟨q, hq, hyq⟩ | hn
    · have := (hok.soft.req o2 e2 h2 q hq).2 y hyq
      omega
    · have := hW.plt o2 y hn
      omega
  · have := dst_lt hok hb2 y hin
    omega

/-- What the loop needs at a block that is no block of a bond. -/
structure AtBlock (s : GenSf TM) (o : Nat) : Prop where
  soft : HoonMap.get s.soft o = none
  nope : NoPE s o

theorem AtBlock.ext {s s' : GenSf TM} {P P' : Nat → Nat → Prop} {o : Nat} (h : AtBlock s o) (hE : WExt s P s' P') :
    AtBlock s' o :=
  ⟨hE.softN o h.soft, hE.nope o h.nope⟩

/-- Ops in front of a block that is no block of a bond. -/
theorem ops_free {s s' : GenSf TM} {P : Nat → Nat → Prop} {o : Nat} {ops : List Pole}
    (h : liftS (addOps o ops) s = some ((), s')) (hW : WI mine need s P) (hB : AtBlock s o)
    (hreg : ∀ p ∈ ops, ∀ y ∈ Opt.poleRegs p, FreeAt s P o y) : WI mine need s' P ∧ WExt s P s' P :=
  step_ops hW h (Or.inl hB.soft) (fun _ => hB.nope) hreg

theorem grow_free {s : GenSf TM} {P : Nat → Nat → Prop} {g' : Gen TM} (hW : WI mine need s P)
    (hg : g' = { s.g with re := g'.re }) (hre : s.g.re ≤ g'.re) :
    WI mine need ⟨g', s.soft, s.sofp⟩ P ∧ WExt s P ⟨g', s.soft, s.sofp⟩ P := by
  have G := step_grow hW hg hre 0 [] (fun r hr => nomatch hr)
  exact ⟨G.1.shrink (fun _ _ hh => Or.inl hh), G.2.shrink (fun _ _ hh => Or.inl hh)⟩

/-- `+kern-need` and `+add-ops` at a block that is no block of a bond. -/
theorem kern_free {s s' : GenSf TM} {P : Nat → Nat → Prop} {o r : Nat} {tgt : Need}
    (h : liftS (do let ops ← kernNeed r tgt; addOps o ops) s = some ((), s')) (hW : WI mine need s P)
    (hB : AtBlock s o) (hr : FreeAll s P r) (htgt : ∀ d ∈ flattenNeed tgt, FreeAt s P o d) :
    WI mine need s' P ∧ WExt s P s' P := by
  obtain ⟨ops, s1, h1, h2⟩ := liftS_bind_some h
  obtain ⟨g1, hk, rfl⟩ := liftS_some h1
  obtain ⟨hg, hre, hregs⟩ := kernNeed_regs hk
  have G := grow_free hW hg hre
  have O := ops_free h2 G.1 (hB.ext G.2) (fun p hp y hy => by
    rcases hregs p hp y hy with rfl | hin | ⟨h1, h2⟩
    · exact (G.2.all _ hr).loc o
    · exact G.2.loc o y (htgt y hin)
    · exact (freeAll_new hW hg h1 h2).loc o)
  exact ⟨O.1, G.2.trans O.2⟩

/-- `sure-loop` at a `%none` part of the input need, at a block. -/
theorem none_free {o : Nat} {up : Option (Nat × Nat × Nat)} {tgt : Need} {s s' : GenSf TM}
    {P : Nat → Nat → Prop} (h : sureNoneT o Option.none up tgt s = some ((), s')) (hW : WI mine need s P)
    (hB : AtBlock s o) (hup : ∀ r a pos, up = some (r, a, pos) → FreeAll s P r)
    (htgt : ∀ d ∈ flattenNeed tgt, FreeAt s P o d) : WI mine need s' P ∧ WExt s P s' P := by
  unfold sureNoneT at h
  by_cases ht : tgt = Need.none
  · rw [ite_eq_left ht] at h
    obtain ⟨_, rfl⟩ := pureS_some h
    exact ⟨hW, WExt.refl _ P⟩
  · rw [ite_eq_right ht] at h
    cases up with
    | none => exact (crashS_ne h).elim
    | some u =>
      obtain ⟨r, a, pos⟩ := u
      exact kern_free h hW hB (hup r a pos rfl) (by rw [flatten_fromPath0]; exact htgt)

/-- **`sure-loop` at a block that is no block of a bond**: the invariant of the walk is kept, with the same
pending registers. -/
theorem loop_free {o : Nat} {P : Nat → Nat → Prop} : ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat)
    (tgt : Need) (s s' : GenSf TM),
    sureLoopT o o Option.none up x nd tgt s = some ((), s') → WI mine need s P → AtBlock s o →
    (∀ r ∈ flattenNeed nd, FreeAll s P r) → (∀ r a pos, up = some (r, a, pos) → FreeAll s P r) →
    (∀ d ∈ flattenNeed tgt, FreeAt s P o d) → WI mine need s' P ∧ WExt s P s' P
  | Need.none, up, x, tgt, s, s', h, hW, hB, hned, hup, htgt => by
    simp only [sureLoopT] at h
    exact none_free h hW hB hup htgt
  | Need.lax _ _ _ _, up, x, tgt, s, s', h, hW, hB, hned, hup, htgt => by
    simp only [sureLoopT] at h
    exact (crashS_ne h).elim
  | Need.this r, up, x, tgt, s, s', h, hW, hB, hned, hup, htgt => by
    simp only [sureLoopT] at h
    exact kern_free h hW hB (hned r (by simp [flattenNeed])) htgt
  | Need.pair pp q, up, x, tgt, s, s', h, hW, hB, hned, hup, htgt => by
    have hupS : ∀ k r a pos, upDownS up k = some (r, a, pos) → FreeAll s P r := fun k r a pos hu => by
      obtain ⟨a0, rfl⟩ := upDown_src hu
      exact hup r a0 pos rfl
    cases tgt with
    | none =>
      simp only [sureLoopT] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact ⟨hW, WExt.refl _ P⟩
    | this d => simp only [sureLoopT] at h; exact none_free h hW hB hup htgt
    | both d th tt => simp only [sureLoopT] at h; exact none_free h hW hB hup htgt
    | pair tp tq =>
      simp only [sureLoopT] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have A := loop_free pp (upDownS up 2) _ tp s s1 h1 hW hB
        (fun r hr => hned r (by simp [flattenNeed, hr])) (hupS 2)
        (fun r hr => htgt r (by simp [flattenNeed, hr]))
      have B := loop_free q (upDownS up 3) _ tq s1 s' h2 A.1 (hB.ext A.2)
        (fun r hr => A.2.all r (hned r (by simp [flattenNeed, hr])))
        (fun r a pos hu => A.2.all r (hupS 3 r a pos hu))
        (fun r hr => A.2.loc o r (htgt r (by simp [flattenNeed, hr])))
      exact ⟨B.1, A.2.trans B.2⟩
    | lax g r th tt =>
      simp only [sureLoopT] at h
      obtain ⟨u0, s0, h0, h⟩ := bindS_some h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have F := ops_free h0 hW hB (fun p hp y hy => by
        simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; exact htgt _ (by simp [flattenNeed])
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          subst hy; exact htgt _ (by simp [flattenNeed]))
      have A := loop_free pp (upDownS up 2) _ th s0 s1 h1 F.1 (hB.ext F.2)
        (fun y hy => F.2.all y (hned y (by simp [flattenNeed, hy])))
        (fun y a pos hu => F.2.all y (hupS 2 y a pos hu))
        (fun y hy => F.2.loc o y (htgt y (by simp [flattenNeed, hy])))
      have B := loop_free q (upDownS up 3) _ tt s1 s' h2 A.1 ((hB.ext F.2).ext A.2)
        (fun y hy => A.2.all y (F.2.all y (hned y (by simp [flattenNeed, hy]))))
        (fun y a pos hu => A.2.all y (F.2.all y (hupS 3 y a pos hu)))
        (fun y hy => A.2.loc o y (F.2.loc o y (htgt y (by simp [flattenNeed, hy]))))
      exact ⟨B.1, (F.2.trans A.2).trans B.2⟩
  | Need.both r hh t, up, x, tgt, s, s', h, hW, hB, hned, hup, htgt => by
    have hr : FreeAll s P r := hned r (by simp [flattenNeed])
    cases tgt with
    | none =>
      simp only [sureLoopT] at h
      obtain ⟨_, rfl⟩ := pureS_some h
      exact ⟨hW, WExt.refl _ P⟩
    | this d =>
      simp only [sureLoopT] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h
        exact ops_free h hW hB (fun p hp y hy => by
          rw [List.mem_singleton] at hp
          subst hp
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact hr.loc o
          · exact htgt _ (by simp [flattenNeed]))
    | lax g d th tt =>
      simp only [sureLoopT] at h
      exact ops_free h hW hB (fun p hp y hy => by
        rcases regs_laxWhole r g d th tt p hp y hy with rfl | hin
        · exact hr.loc o
        · exact htgt y hin)
    | pair tp tq =>
      simp only [sureLoopT] at h
      rw [ite_eq_right (by simp [askWhole])] at h
      obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
      have A := loop_free hh (some (r, 2, x)) _ tp s s1 h1 hW hB
        (fun y hy => hned y (by simp [flattenNeed, hy]))
        (fun r' a pos hu => by cases hu; exact hr)
        (fun y hy => htgt y (by simp [flattenNeed, hy]))
      have B := loop_free t (some (r, 3, x)) _ tq s1 s' h2 A.1 (hB.ext A.2)
        (fun y hy => A.2.all y (hned y (by simp [flattenNeed, hy])))
        (fun r' a pos hu => by cases hu; exact A.2.all _ hr)
        (fun y hy => A.2.loc o y (htgt y (by simp [flattenNeed, hy])))
      exact ⟨B.1, A.2.trans B.2⟩
    | both d th tt =>
      simp only [sureLoopT] at h
      by_cases hrd : r = d
      · rw [ite_eq_left hrd] at h; exact (crashS_ne h).elim
      · rw [ite_eq_right hrd] at h
        rw [ite_eq_right (by simp [askWhole])] at h
        obtain ⟨u0, s0, h0, h⟩ := bindS_some h
        obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
        have F := ops_free h0 hW hB (fun p hp y hy => by
          rw [List.mem_singleton] at hp
          subst hp
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact hr.loc o
          · exact htgt _ (by simp [flattenNeed]))
        have A := loop_free hh (some (r, 2, x)) _ th s0 s1 h1 F.1 (hB.ext F.2)
          (fun y hy => F.2.all y (hned y (by simp [flattenNeed, hy])))
          (fun r' a pos hu => by cases hu; exact F.2.all _ hr)
          (fun y hy => F.2.loc o y (htgt y (by simp [flattenNeed, hy])))
        have B := loop_free t (some (r, 3, x)) _ tt s1 s' h2 A.1 ((hB.ext F.2).ext A.2)
          (fun y hy => A.2.all y (F.2.all y (hned y (by simp [flattenNeed, hy]))))
          (fun r' a pos hu => by cases hu; exact A.2.all _ (F.2.all _ hr))
          (fun y hy => A.2.loc o y (F.2.loc o y (htgt y (by simp [flattenNeed, hy]))))
        exact ⟨B.1, (F.2.trans A.2).trans B.2⟩

/-- **The entry invariant of one entry** (`o`, `sur`) of the lazy need: its need names no register twice; at a
soft label it holds no `%lax` and its registers are pending at the call of the label; at a block, the block is no block of a bond, no
plain block and no epilogue, and its registers are free of every open call that reaches the block. -/
structure EntOK (s : GenSf TM) (P : Nat → Nat → Prop) (o : Nat) (sur : Sure LS) : Prop where
  nodup : (flattenNeed sur.ned).Nodup
  nolax : ∀ p, HoonMap.get s.sofp o = some p → noLax sur.ned = true
  soft : ∀ p, HoonMap.get s.sofp o = some p → ∀ r ∈ flattenNeed sur.ned, P p.o r
  free : HoonMap.get s.sofp o = none → AtBlock s o ∧ ∀ d ∈ flattenNeed sur.ned, FreeAt s P o d

theorem EntOK.ext {s s' : GenSf TM} {P P' : Nat → Nat → Prop} {o : Nat} {sur : Sure LS} (h : EntOK s P o sur)
    (hX : WExt s P s' P') (hsoft : ∀ p, HoonMap.get s.sofp o = some p → ∀ r ∈ flattenNeed sur.ned, P' p.o r) :
    EntOK s' P' o sur :=
  ⟨h.nodup, fun p hp => h.nolax p (by rw [← hX.sofp]; exact hp),
    fun p hp r hr => hsoft p (by rw [← hX.sofp]; exact hp) r hr, fun hn => by
    obtain ⟨hB, hf⟩ := h.free (by rw [← hX.sofp]; exact hn)
    exact ⟨hB.ext hX, fun d hd => hX.loc o d (hf d hd)⟩⟩

/-- The head block of an open call is no block of a bond, no plain block, no `last` block and no epilogue: the
labels of the open calls are apart (`PreR.nodup`, `PreR.disj`). -/
theorem head_free {s : GenSf TM} {P : Nat → Nat → Prop} {o : Nat} {c : SoftCall} (hR : PreR mine need s P)
    (hc : HoonMap.get s.soft o = some c) : HoonMap.get s.soft c.head = none ∧ NoPE s c.head := by
  have hown : c.head ∈ ownL o c := by simp [ownL]
  have hnd' : (c.head :: o :: c.last :: c.plain :: epiOf c).Nodup := hR.nodup o c hc
  have h1 : c.head ≠ o ∧ c.head ≠ c.last ∧ c.head ≠ c.plain ∧ c.head ∉ epiOf c := by
    simpa [List.mem_cons, not_or] using (List.nodup_cons.1 hnd').1
  have hoth : ∀ o2 e2, HoonMap.get s.soft o2 = some e2 → o2 ≠ o → ∀ x ∈ ownL o2 e2, x ≠ c.head :=
    fun o2 e2 h2 hne x hx he => hR.disj o c o2 e2 hc h2 (Ne.symm hne) c.head hown (by rw [← he]; exact hx)
  have hnb : HoonMap.get s.soft c.head = none := by
    cases hh : HoonMap.get s.soft c.head with
    | none => rfl
    | some e2 => exact absurd rfl (hoth c.head e2 hh h1.1 c.head (by simp [ownL]))
  refine ⟨hnb, fun o2 e2 h2 => ?_⟩
  by_cases ho : o2 = o
  · subst ho
    rw [hc] at h2
    cases h2
    exact ⟨Ne.symm h1.2.2.1, Ne.symm h1.2.1, fun ep body hk ha he => (SoftCall.no_epil ha).elim⟩
  · have hx := hoth o2 e2 h2 ho
    exact ⟨hx _ (by simp [ownL]), hx _ (by simp [ownL]), fun ep body hk ha => (SoftCall.no_epil ha).elim⟩

/-- **`+whole-pre` in the walk**: only `re-gen` grows; the registers of the need it produces and of its conses
are free of every open call (they are registers of the need the function is entered with, or new). -/
theorem whole_step {ned tgt bot : Need} {kon : List Pole} {s : GenSf TM} {g3 : Gen TM} {P : Nat → Nat → Prop}
    (h : wholePre ned tgt [] s.g = some ((bot, kon), g3)) (hW : WI mine need s P)
    (hsrc : ∀ r ∈ flattenNeed ned, FreeAll s P r) :
    WI mine need ⟨g3, s.soft, s.sofp⟩ P ∧ WExt s P ⟨g3, s.soft, s.sofp⟩ P ∧
      (∀ x ∈ flattenNeed bot, FreeAll ⟨g3, s.soft, s.sofp⟩ P x) ∧
      (∀ q ∈ kon, ∀ x ∈ Opt.poleRegs q, FreeAll ⟨g3, s.soft, s.sofp⟩ P x) := by
  obtain ⟨ops, e, hg, hre, hregs, hregsB, _⟩ :=
    wholePre_regs ned tgt [] s.g g3 bot kon h (fun r hr => (hsrc r hr).1)
  rw [List.nil_append] at e
  subst e
  have G := grow_free hW hg hre
  refine ⟨G.1, G.2, fun x hx => ?_, fun q hq x hx => ?_⟩
  · rcases hregsB x hx with h1 | h1
    · exact G.2.all x (hsrc x h1)
    · exact freeAll_new hW hg h1.1 h1.2
  · rcases (hregs q hq x hx).2 with h1 | h1
    · exact G.2.all x (hsrc x h1)
    · exact freeAll_new hW hg h1 (hregs q hq x hx).1

/-- **The end of `+coerce-sure`** (`coerceKon`): at a block nothing is emitted, and the conses are handed back
or there is none; at a soft label the conses go to the front of the head block of its call, which is no block
of a bond, and nothing is handed back. -/
theorem kon_step {sof : Option SoftPart} {top bot : Need} {kon : List Pole} {s s' : GenSf TM}
    {P : Nat → Nat → Prop} {r : Need × List Pole} (h : coerceKon sof top bot kon s = some (r, s'))
    (hW : WI mine need s P) (hreg : ∀ p ∈ kon, ∀ y ∈ Opt.poleRegs p, FreeAll s P y) :
    WI mine need s' P ∧ WExt s P s' P ∧ (r = (top, []) ∨ (sof = Option.none ∧ r = (bot, kon))) := by
  unfold coerceKon at h
  obtain ⟨s0, s1, h0, h⟩ := bindS_some h
  have e0 : some (s, s) = some (s0, s1) := h0
  cases e0
  by_cases hc : (kon.isEmpty || s.g.drop) = true
  · rw [ite_eq_left hc] at h
    obtain ⟨rfl, rfl⟩ := pureS_some h
    exact ⟨hW, WExt.refl _ P, Or.inl rfl⟩
  · rw [ite_eq_right hc] at h
    cases sof with
    | none =>
      obtain ⟨rfl, rfl⟩ := pureS_some h
      exact ⟨hW, WExt.refl _ P, Or.inr ⟨rfl, rfl⟩⟩
    | some p =>
      obtain ⟨hd, s2, h1, h⟩ := bindS_some h
      have h1' : (HoonMap.get s.soft p.o).map (fun c => (c.head, s)) = some (hd, s2) := h1
      cases hg : HoonMap.get s.soft p.o with
      | none => rw [hg] at h1'; cases h1'
      | some c =>
        rw [hg] at h1'
        cases h1'
        obtain ⟨u, s3, h2, h⟩ := bindS_some h
        obtain ⟨rfl, rfl⟩ := pureS_some h
        obtain ⟨hnb, hnope⟩ := head_free hW.pre hg
        have O := step_ops hW h2 (Or.inl hnb) (fun _ => hnope) (fun q hq y hy => (hreg q hq y hy).loc _)
        exact ⟨O.1, O.2, Or.inl rfl⟩

/-- `?~(kon gen (add-ops o kon))` of `+coerce-lazy`: the conses that `+coerce-sure` handed back, in front of a
block that is no block of a bond. -/
theorem konAdd_step {o : Nat} {kon : List Pole} {s s' : GenSf TM} {P : Nat → Nat → Prop}
    (h : konAdd o kon s = some ((), s')) (hW : WI mine need s P) (hB : kon ≠ [] → AtBlock s o)
    (hreg : ∀ p ∈ kon, ∀ y ∈ Opt.poleRegs p, FreeAll s P y) : WI mine need s' P ∧ WExt s P s' P := by
  unfold konAdd at h
  by_cases hc : kon.isEmpty = true
  · rw [ite_eq_left hc] at h
    obtain ⟨_, rfl⟩ := pureS_some h
    exact ⟨hW, WExt.refl _ P⟩
  · rw [ite_eq_right hc] at h
    exact ops_free h hW (hB (fun e => hc (by rw [e]; rfl))) (fun p hp y hy => (hreg p hp y hy).loc o)

/-- **`+coerce-sure` of one entry of the checked walk**: the invariant is kept, and the only registers that are
no longer pending are those of the need of the entry at the call of its soft label.  The registers of the need
it produces and of the conses it hands back are free of every open call, and conses are handed back only at a
block that is no block of a bond. -/
theorem entry_step {nedIn : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    {P : Nat → Nat → Prop} {r : Need × List Pole} (h : coerceLazyT nedIn o sur less s = some (r, s'))
    (hW : WI mine need s P) (hsrc : ∀ r ∈ flattenNeed nedIn, FreeAll s P r) (hE : EntOK s P o sur) :
    ∃ P', WI mine need s' P' ∧ WExt s P s' P' ∧
      (∀ o' r, P o' r → P' o' r ∨ ∃ p, HoonMap.get s.sofp o = some p ∧ o' = p.o ∧ r ∈ flattenNeed sur.ned) ∧
      (∀ x ∈ flattenNeed r.1, FreeAll s' P' x) ∧ (∀ q ∈ r.2, ∀ x ∈ Opt.poleRegs q, FreeAll s' P' x) ∧
      (r.2 ≠ [] → AtBlock s' o) := by
  obtain ⟨lok, opn, pre, tgt, lop, g1, s2, bot, kon, g3, s4, hsane, hlok, hop, hsrl, hsoftc, hadd, hwp, hloop,
    hkon⟩ := coerceLazyT_parts h
  have hsb : (flattenNeed opn).Sublist (flattenNeed sur.ned) := by
    have := laxOpen_sub nedIn sur.ned (looks lok)
    rw [hop] at this; exact this
  have hpreR : ∀ q ∈ pre, ∀ x ∈ Opt.poleRegs q, x ∈ flattenNeed sur.ned := by
    have := laxOpen_regs nedIn sur.ned (looks lok)
    rw [hop] at this; exact this
  have hlt : ∀ x ∈ flattenNeed sur.ned, x < s.g.re := fun x hx => by
    cases hp : HoonMap.get s.sofp o with
    | none => exact ((hE.free hp).2 x hx).1
    | some p => exact hW.plt _ _ (hE.soft p hp x hx)
  obtain ⟨hg, hre, hndT, hregT, hregL, _, _⟩ :=
    sureRequireLook_sem ⟨opn, lok⟩ s.g g1 tgt lop hsrl (hE.nodup.sublist hsb) (fun x hx => hlt x (hsb.subset hx))
  have hregT' : ∀ x ∈ flattenNeed tgt, x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < g1.re) :=
    fun x hx => (hregT x hx).imp (fun h => hsb.subset h) id
  have hregL' : ∀ q ∈ pre ++ lop, ∀ x ∈ Opt.poleRegs q,
      x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < g1.re) := fun q hq x hx => by
    rcases List.mem_append.1 hq with hq | hq
    · exact Or.inl (hpreR q hq x hx)
    · exact (hregL q hq x hx).imp (fun h => hsb.subset h) id
  cases hp : HoonMap.get s.sofp o with
  | some p =>
    simp only [hp] at hadd hloop hkon
    have hl := hsoftc (by rw [hp]; rfl)
    obtain ⟨hpre0, hlop0⟩ := List.append_eq_nil_iff.1 hl
    subst hpre0
    subst hlop0
    rw [List.nil_append] at hadd
    have hnlo : noLax opn = true := by
      have := (laxOpen_noLax nedIn sur.ned (looks lok) (hE.nolax p hp)).1
      rw [hop] at this; exact this
    have hnl := (sureRequireLook_noLax hsrl hnlo).1
    have G := step_grow hW hg hre p.o ((flattenNeed tgt).filter fun r => decide (s.g.re ≤ r)) (fun r hr => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hr
      have h2' : s.g.re ≤ r := of_decide_eq_true h2
      rcases hregT' r h1 with h3 | h3
      · have := hlt r h3; omega
      · exact h3)
    have O := step_ops G.1 hadd (Or.inr rfl) (fun hh => (hh rfl).elim) (fun q hq => (nomatch hq))
    have hp2 : HoonMap.get s2.sofp o = some p := by rw [O.2.sofp]; exact hp
    have Wp := whole_step hwp O.1 (fun x hx => O.2.all x (G.2.all x (hsrc x hx)))
    have hp3 : HoonMap.get (⟨g3, s2.soft, s2.sofp⟩ : GenSf TM).sofp o = some p := hp2
    have L := loop_soft bot Option.none 1 tgt _ s4 _ hloop Wp.1 hp3 Wp.2.2.1 (fun r a pos hu => (nomatch hu))
      (fun r hr => by
        rcases hregT' r hr with h3 | h3
        · exact Or.inl (hE.soft p hp r h3)
        · exact Or.inr ⟨rfl, List.mem_filter.2 ⟨hr, decide_eq_true h3.1⟩⟩) hndT hnl
    have K := kon_step hkon L.1 (fun q hq y hy => L.2.all y (Wp.2.2.2 q hq y hy))
    have hr : r = (nedIn, []) := K.2.2.elim id (fun a => absurd a.1 (Option.some_ne_none p))
    subst hr
    refine ⟨_, K.1, (((G.2.trans O.2).trans Wp.2.1).trans L.2).trans K.2.1, fun o' r hr => ?_,
      fun x hx => K.2.1.all x (L.2.all x (Wp.2.1.all x (O.2.all x (G.2.all x (hsrc x hx))))),
      fun q hq => absurd hq List.not_mem_nil, fun hh => (hh rfl).elim⟩
    by_cases hc : o' = p.o ∧ r ∈ flattenNeed tgt
    · refine Or.inr ⟨p, rfl, hc.1, ?_⟩
      rcases hregT' r hc.2 with h3 | h3
      · exact h3
      · have := hW.plt o' r hr; omega
    · exact Or.inl ⟨Or.inl hr, hc⟩
  | none =>
    simp only [hp] at hadd hloop hkon
    obtain ⟨hB, hfree⟩ := hE.free hp
    have G := grow_free hW hg hre
    have hnew : ∀ y, (y ∈ flattenNeed sur.ned ∨ (s.g.re ≤ y ∧ y < g1.re)) → FreeAt ⟨g1, s.soft, s.sofp⟩ P o y :=
      fun y hy => hy.elim (fun h3 => G.2.loc o y (hfree y h3)) (fun h3 => (freeAll_new hW hg h3.1 h3.2).loc o)
    have O := ops_free hadd G.1 (hB.ext G.2) (fun q hq y hy => hnew y (hregL' q hq y hy))
    have Wp := whole_step hwp O.1 (fun x hx => O.2.all x (G.2.all x (hsrc x hx)))
    have hB3 : AtBlock (⟨g3, s2.soft, s2.sofp⟩ : GenSf TM) o := ((hB.ext G.2).ext O.2).ext Wp.2.1
    have L := loop_free bot Option.none 1 tgt _ s4 hloop Wp.1 hB3 Wp.2.2.1 (fun r a pos hu => (nomatch hu))
      (fun d hd => Wp.2.1.loc o d (O.2.loc o d (hnew d (hregT' d hd))))
    have K := kon_step hkon L.1 (fun q hq y hy => L.2.all y (Wp.2.2.2 q hq y hy))
    have hB5 : AtBlock s' o := (hB3.ext L.2).ext K.2.1
    refine ⟨P, K.1, (((G.2.trans O.2).trans Wp.2.1).trans L.2).trans K.2.1, fun o' r hr => Or.inl hr, ?_, ?_,
      fun _ => hB5⟩
    · rcases K.2.2 with e | ⟨_, e⟩
      · subst e
        exact fun x hx => K.2.1.all x (L.2.all x (Wp.2.1.all x (O.2.all x (G.2.all x (hsrc x hx)))))
      · subst e
        exact fun x hx => K.2.1.all x (L.2.all x (Wp.2.2.1 x hx))
    · rcases K.2.2 with e | ⟨_, e⟩
      · subst e
        exact fun q hq => absurd hq List.not_mem_nil
      · subst e
        exact fun q hq x hx => K.2.1.all x (L.2.all x (Wp.2.2.2 q hq x hx))

/-- **One entry of the checked walk**, with the conses it handed back put in front of its block: the invariant
is kept, and the only registers that are no longer pending are those of the need of the entry at the call of
its soft label. -/
theorem ent_step {nedIn : Need} {less : Cape} {o : Nat} {sur : Sure LS} {s s' : GenSf TM}
    {P : Nat → Nat → Prop} (h : coerceEntT nedIn less o sur s = some ((), s')) (hW : WI mine need s P)
    (hsrc : ∀ r ∈ flattenNeed nedIn, FreeAll s P r) (hE : EntOK s P o sur) :
    ∃ P', WI mine need s' P' ∧ WExt s P s' P' ∧
      ∀ o' r, P o' r → P' o' r ∨ ∃ p, HoonMap.get s.sofp o = some p ∧ o' = p.o ∧ r ∈ flattenNeed sur.ned := by
  unfold coerceEntT at h
  obtain ⟨r, s1, h1, h2⟩ := bindS_some h
  obtain ⟨n1, kon⟩ := r
  obtain ⟨P1, hW1, hX1, hfr, _, hk, hB⟩ := entry_step h1 hW hsrc hE
  have A := konAdd_step (o := o) (kon := kon) h2 hW1 hB hk
  exact ⟨P1, A.1, hX1.trans A.2, hfr⟩

/-- Two entries at soft labels of the same call name different registers. -/
def ApartE (sp : TM SoftPart) (a b : Nat × Sure LS) : Prop :=
  ∀ pa pb, HoonMap.get sp a.1 = some pa → HoonMap.get sp b.1 = some pb → pa.o = pb.o →
    ∀ r ∈ flattenNeed a.2.ned, r ∉ flattenNeed b.2.ned

/-- The fold over the entries. -/
theorem ents_fold {nedIn : Need} {less : Cape} : ∀ (L : List (LazyEnt LS)) (s s' : GenSf TM)
    (P : Nat → Nat → Prop),
    walkEntsS (coerceEntT nedIn less) L s = some ((), s') → WI mine need s P →
    (∀ r ∈ flattenNeed nedIn, FreeAll s P r) → (∀ e ∈ L, EntOK s P e.o e.sure) →
    (L.map fun e => (e.o, e.sure)).Pairwise (ApartE s.sofp) →
    ∃ P', WI mine need s' P' ∧ WExt s P s' P'
  | [], s, s', P, h, hW, _, _, _ => by
    obtain ⟨_, rfl⟩ := pureS_some h
    exact ⟨P, hW, WExt.refl _ P⟩
  | e :: rest, s, s', P, h, hW, hsrc, hE, hA => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
    obtain ⟨P1, hW1, hX1, hfr⟩ := ent_step h1 hW hsrc (hE e (List.mem_cons_self ..))
    rw [List.map_cons, List.pairwise_cons] at hA
    obtain ⟨P2, hW2, hX2⟩ := ents_fold rest s1 s' P1 h2 hW1 (fun r hr => hX1.all r (hsrc r hr))
      (fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).ext hX1 (fun p' hp' r hr => by
        rcases hfr p'.o r ((hE e' (List.mem_cons_of_mem _ he')).soft p' hp' r hr) with h3 | ⟨p, hpe, ho, hr'⟩
        · exact h3
        · exact (hA.1 (e'.o, e'.sure) (List.mem_map.2 ⟨e', he', rfl⟩) p p' hpe hp' ho.symm r hr' hr).elim))
      (by rw [hX1.sofp]; exact hA.2)
    exact ⟨P2, hW2, hX1.trans hX2⟩

/-- **The entry invariant of the walk of `+coerce-lazy`**, at the state in front of it (behind
`+shape-collapse`): the invariant of the walk with the pending registers `P`; every register of the need that
the function is entered with is below `re-gen` and free of every open call; `EntOK` of the sure need at the
`next` and of every entry; two entries at soft labels of the same call name different registers.  `P` is
the registers of the needs of the entries at soft labels, each at the call of its label.  `walkIn_of_s1` gives it. -/
structure WalkIn (mine : Rets) (need : Bell → Option NeedOrd) (s : GenSf TM) (P : Nat → Nat → Prop) (nedIn : Need) (o : Nat)
    (laz : Lazy LS) : Prop where
  wi : WI mine need s P
  src : ∀ r ∈ flattenNeed nedIn, FreeAll s P r
  head : EntOK s P o laz.sure
  ents : ∀ e ∈ laz.ents, EntOK s P e.o e.sure
  apart : ((o, laz.sure) :: laz.ents.map fun e => (e.o, e.sure)).Pairwise (ApartE s.sofp)

/-- **The fold**: the checked walk of `+coerce-lazy` keeps the invariant of the walk. -/
theorem walk_fold {nedIn : Need} {less : Cape} {o : Nat} {laz : Lazy LS} {s s' : GenSf TM}
    {P : Nat → Nat → Prop} (h : coerceLazyLT nedIn less o laz s = some ((), s'))
    (hpre : WalkIn mine need s P nedIn o laz) : ∃ P', WI mine need s' P' ∧ WExt s P s' P' := by
  unfold coerceLazyLT at h
  obtain ⟨r, s1, h1, h⟩ := bindS_some h
  obtain ⟨ned1, kon⟩ := r
  try dsimp only at h
  obtain ⟨u2, s2, h2, h3⟩ := bindS_some h
  obtain ⟨P1, hW1, hX1, hfr, hn1, hk1, hB1⟩ := entry_step h1 hpre.wi hpre.src hpre.head
  have hA := List.pairwise_cons.1 hpre.apart
  obtain ⟨P2, hW2, hX2⟩ := ents_fold laz.ents s1 s2 P1 h2 hW1 hn1
    (fun e' he' => (hpre.ents e' he').ext hX1 (fun p' hp' r hr => by
      rcases hfr p'.o r ((hpre.ents e' he').soft p' hp' r hr) with h3 | ⟨p, hpe, ho, hr'⟩
      · exact h3
      · exact (hA.1 (e'.o, e'.sure) (List.mem_map.2 ⟨e', he', rfl⟩) p p' hpe hp' ho.symm r hr' hr).elim))
    (by rw [hX1.sofp]; exact hA.2)
  have A := konAdd_step (o := o) (kon := kon) h3 hW2 (fun hh => (hB1 hh).ext hX2)
    (fun q hq y hy => hX2.all y (hk1 q hq y hy))
  exact ⟨P2, A.1, (hX1.trans hX2).trans A.2⟩

/-- `StartOK` of an open call behind the walk, with no soft label, from `StartOK` in front of it. -/
theorem WExt.start {s s' : GenSf TM} {P P' : Nat → Nat → Prop} (hX : WExt s P s' P') (sp : TM SoftPart) {x : Nat}
    {e' : SoftCall} {j : Jmp} (h' : HoonMap.get s'.soft x = some e')
    (hS : ∀ e, HoonMap.get s.soft x = some e → StartOK s x e j) : StartOK ⟨s'.g, s'.soft, sp⟩ x e' j := by
  obtain ⟨e, he, ek, eo, ep, ea, el⟩ := hX.calls x e' h'
  have h0 := hS e he
  refine ⟨h0.bond, by rw [el]; exact h0.last, fun r hr => Nat.lt_of_lt_of_le (h0.args r hr) hX.re,
    fun hk => by rw [ep]; exact h0.dom (by rw [← ek]; exact hk)⟩

/-! ## 5. The tops on the entry invariant -/

/-- What the fold gives at s3: the hypotheses of `fin_of_pre`. -/
theorem walk_s3 {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {pes : Option NeedOrd}
    {str : Straight TM} (S : MemberSteps env snd b nm pes str) {P : Nat → Nat → Prop}
    (hPre : WalkIn env.mine env.need ({ S.s1 with g := S.g2 } : GenSf TM) P S.nedF S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true)
    (hS : ∀ x e, HoonMap.get S.s1.soft x = some e →
      StartOK ({ S.s1 with g := S.g2 } : GenSf TM) x e (jmp0 S.nex.th.there))
    (hlab : S.nex.th.there < S.g2.bo) :
    ∃ P', PreR env.mine env.need S.s3 P' ∧ TriesAll S.s3 ∧
      (∀ x e, HoonMap.get S.s3.soft x = some e →
        StartOK ⟨S.s3.g, S.s3.soft, HoonMap.empty⟩ x e (jmp0 S.nex.th.there)) ∧
      S.nex.th.there < S.s3.g.bo := by
  obtain ⟨⟨u, s3'⟩, hT'⟩ := Option.isSome_iff_exists.1 hT
  have hm := coerceLazyLT_model hT'
  have e3 : s3' = S.s3 := by
    have := hm.symm.trans S.coerce
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at this
    exact this
  subst e3
  obtain ⟨P', hW, hX⟩ := walk_fold hT' hPre
  exact ⟨P', hW.pre, hW.tries, fun x e he => hX.start HoonMap.empty he (hS x), Nat.lt_of_lt_of_le hlab hX.bo⟩

/-- **(FIN) from the entry invariant of the walk.**  What it takes beside `Cls`: the three fields of
`RunLeaves` at s1; the simulation across `+coerce-lazy` (`CoerceSim`); at the state in front of `+coerce-lazy`
the entry invariant `WalkIn`, `StartOK` of every open call at the entry jump, and the entry label below
`bo-gen`; and that the checked walk does not fail ((TRIES-ANY-RE) behind each ask). -/
theorem fin_of_walk (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop}
    (hPre : WalkIn env.mine env.need ({ S.s1 with g := S.g2 } : GenSf TM) P S.nedF S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true)
    (hS : ∀ x e, HoonMap.get S.s1.soft x = some e →
      StartOK ({ S.s1 with g := S.g2 } : GenSf TM) x e (jmp0 S.nex.th.there))
    (hlab : S.nex.th.there < S.g2.bo)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAt (gul := gul) env.need env.rets code b nm str :=
  (walk_s3 S hPre hT hS hlab).elim fun P' h' =>
    fin_of_pre (gul := gul) env snd code b nm hc hen hsr hcl S L hSim h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 hrm

/-! ## 6. From the state behind `+run`: the registers of `ned-final` are new -/

/-- `+need-ord-alloc-regs`: only `re-gen` grows, and every register of the need it returns is new. -/
theorem allocRegs_fresh : ∀ (n : NeedOrd) (g g' : Gen TM) (nd : Need), needOrdAllocRegs n g = some (nd, g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ ∀ r ∈ flattenNeed nd, g.re ≤ r ∧ r < g'.re
  | NeedOrd.none, g, g', nd, h => by
    simp only [needOrdAllocRegs] at h
    have h' : some (Need.none, g) = some (nd, g') := h
    cases h'
    exact ⟨rfl, Nat.le_refl _, fun r hr => nomatch hr⟩
  | NeedOrd.this, g, g', nd, h => by
    simp only [needOrdAllocRegs] at h
    have h' : some (Need.this g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (nd, g') := h
    cases h'
    refine ⟨rfl, Nat.le_succ _, fun r hr => ?_⟩
    simp only [flattenNeed, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | NeedOrd.pair p q, g, g', nd, h => by
    simp only [needOrdAllocRegs] at h
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨t, g2, e2, h⟩ := bindC_some h
    obtain ⟨a1, b1, c1⟩ := allocRegs_fresh p g g1 hh e1
    obtain ⟨a2, b2, c2⟩ := allocRegs_fresh q g1 g2 t e2
    by_cases hc : hh = Need.none ∧ t = Need.none
    · rw [ite_eq_left hc] at h; simp [crashM] at h
    · rw [ite_eq_right hc] at h
      have h' : some (Need.pair hh t, g2) = some (nd, g') := h
      cases h'
      refine ⟨reOnly_trans a1 a2, by omega, fun r hr => ?_⟩
      simp only [flattenNeed, List.mem_append] at hr
      rcases hr with hr | hr
      · have := c1 r hr; omega
      · have := c2 r hr; omega
  | NeedOrd.both p q, g, g', nd, h => by
    simp only [needOrdAllocRegs] at h
    obtain ⟨r0, g0, e0, h⟩ := bindC_some h
    have e0' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (r0, g0) := e0
    cases e0'
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨t, g2, e2, h⟩ := bindC_some h
    obtain ⟨a1, b1, c1⟩ := allocRegs_fresh p _ g1 hh e1
    obtain ⟨a2, b2, c2⟩ := allocRegs_fresh q g1 g2 t e2
    have b1' : g.re + 1 ≤ g1.re := b1
    by_cases hc : hh = Need.none ∧ t = Need.none
    · rw [ite_eq_left hc] at h; simp [crashM] at h
    · rw [ite_eq_right hc] at h
      have h' : some (Need.both g.re hh t, g2) = some (nd, g') := h
      cases h'
      refine ⟨reOnly_trans (g := g) (g1 := g1) a1 a2, by omega, fun r hr => ?_⟩
      simp only [flattenNeed, List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | hr | hr
      · omega
      · have := c1 r hr; have : g.re + 1 ≤ r := this.1; omega
      · have := c2 r hr; omega
  | NeedOrd.lax p q, g, g', nd, h => by
    simp only [needOrdAllocRegs] at h
    obtain ⟨r0, g0, e0, h⟩ := bindC_some h
    have e0' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (r0, g0) := e0
    cases e0'
    obtain ⟨r1, g0', e0, h⟩ := bindC_some h
    have e0' : some (g.re + 1, ({ g with re := g.re + 1 + 1 } : Gen TM)) = some (r1, g0') := e0
    cases e0'
    obtain ⟨hh, g1, e1, h⟩ := bindC_some h
    obtain ⟨t, g2, e2, h⟩ := bindC_some h
    obtain ⟨a1, b1, c1⟩ := allocRegs_fresh p _ g1 hh e1
    obtain ⟨a2, b2, c2⟩ := allocRegs_fresh q g1 g2 t e2
    have b1' : g.re + 1 + 1 ≤ g1.re := b1
    have h' : some (Need.lax g.re (g.re + 1) hh t, g2) = some (nd, g') := h
    cases h'
    refine ⟨reOnly_trans (g := g) (g1 := g1) a1 a2, by omega, fun r hr => ?_⟩
    simp only [flattenNeed, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | rfl | hr | hr
    · omega
    · omega
    · have := c1 r hr; have : g.re + 1 + 1 ≤ r := this.1; omega
    · have := c2 r hr; omega

/-- `+collapse-shape`: only `re-gen` grows, and every register of `ned-final` is new. -/
theorem collapseShapeS_fresh {nex : NextL LS} {cape : Cape} {g g2 : Gen TM} {nedF : Need} {laz : Lazy LS} {o : Nat}
    (h : collapseShapeS nex ⟨cape, hel⟩ fre g = some ((nedF, laz, o), g2)) :
    g2 = { g with re := g2.re } ∧ g.re ≤ g2.re ∧ ∀ r ∈ flattenNeed nedF, g.re ≤ r ∧ r < g2.re := by
  unfold collapseShapeS at h
  split at h
  · cases h
  · cases hs : shapeColH nex.laz ⟨cape, hel⟩ fre with
    | none => rw [hs] at h; cases h
    | some ord =>
      rw [hs] at h
      cases ha : needOrdAllocRegs ord g with
      | none => simp [ha] at h
      | some x =>
        obtain ⟨nd, g'⟩ := x
        simp [ha] at h
        obtain ⟨⟨rfl, _, _⟩, rfl⟩ := h
        exact allocRegs_fresh ord g g' nd ha

/-- **What the fold takes at the state behind `+run`** (`s1`, with the lazy need `laz` and the block `o` of the
`next`): the invariant of the walk with the pending registers `P`, `EntOK` of the sure need at `o` and of every entry,
`ApartE`, `StartOK` of every open call at the jump to `o`, and `o` below `bo-gen`.  A theorem at the state of a
compile (`s1Pre_of`, `FinAdapt.lean`), with `P` = the registers of the needs of the entries at soft labels, each at the call of its label. -/
structure S1Pre (mine : Rets) (need : Bell → Option NeedOrd) (s : GenSf TM) (P : Nat → Nat → Prop) (o : Nat) (laz : Lazy LS) :
    Prop where
  wi : WI mine need s P
  head : EntOK s P o laz.sure
  ents : ∀ e ∈ laz.ents, EntOK s P e.o e.sure
  apart : ((o, laz.sure) :: laz.ents.map fun e => (e.o, e.sure)).Pairwise (ApartE s.sofp)
  start : ∀ x e, HoonMap.get s.soft x = some e → StartOK s x e (jmp0 o)
  lab : o < s.g.bo

/-- **The entry invariant of the walk from the state behind `+run`**: `+shape-collapse` only raises `re-gen`,
and the registers of `ned-final` are new, so they are free of every open call. -/
theorem walkIn_of_s1 {s : GenSf TM} {P : Nat → Nat → Prop} {o : Nat} {laz : Lazy LS} {g2 : Gen TM} {nedF : Need}
    (h1 : S1Pre mine need s P o laz) (hg : g2 = { s.g with re := g2.re }) (hre : s.g.re ≤ g2.re)
    (hnew : ∀ r ∈ flattenNeed nedF, s.g.re ≤ r ∧ r < g2.re) :
    WalkIn mine need ⟨g2, s.soft, s.sofp⟩ P nedF o laz ∧
      (∀ x e, HoonMap.get s.soft x = some e → StartOK ⟨g2, s.soft, s.sofp⟩ x e (jmp0 o)) ∧ o < g2.bo := by
  have G := grow_free h1.wi hg hre
  refine ⟨⟨G.1, fun r hr => freeAll_new h1.wi hg (hnew r hr).1 (hnew r hr).2,
    h1.head.ext G.2 h1.head.soft, fun e he => (h1.ents e he).ext G.2 (h1.ents e he).soft, h1.apart⟩,
    fun x e he => G.2.start s.sofp he (h1.start x), Nat.lt_of_lt_of_le h1.lab G.2.bo⟩

/-- **(FIN) from the state behind `+run`.**  What it takes beside `Cls`: the three fields of `RunLeaves` at s1;
the simulation across `+coerce-lazy` (`CoerceSim`); `S1Pre` at s1; and that the checked walk does not fail. -/
theorem fin_of_s1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (h1 : S1Pre env.mine env.need S.s1 P S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAt (gul := gul) env.need env.rets code b nm str :=
  have hf := collapseShapeS_fresh S.col
  have hw := walkIn_of_s1 (nedF := S.nedF) h1 hf.1 hf.2.1 hf.2.2
  fin_of_walk env snd code b nm hc hen hsr hcl S L hSim hw.1 hT hw.2.1 hw.2.2 hrm

end Formalization.SkaModel.RunSpec
