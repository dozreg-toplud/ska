import lemmas.Fin.FinPre

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Toward `CoerceSim`: `+coerce-lazy` at blocks is a walk with a gate (track FIN, run four, 2026-12-20)

Step (A) of the plan of the report, section 24.1.  At a state where neither the block of the `next` nor the
block of an entry is a soft label, `coerceLazyLS` is `walkLazy` with the gate `coerceGate` in `CM`: the copy of
`+coerce-sure` without its soft branches.  This is the form that `walk_wk` (`RunS/RunMede.lean`) takes: the law
of the gate at one entry (`GateLaw`) gives `Wk` for the whole walk.  The gate law itself (step (B)) is NOT here.
Imported by no top. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- `sureNoneS` at a block. -/
def sureNoneG (o : Nat) (up : Option (Nat × Nat × Nat)) (tgt : Need) : CM TM Unit :=
  if tgt = Need.none then pure () else
  match up with
  | Option.none => crashM
  | some (r, a, _) => do let ops ← kernNeed r (fromPath tgt a); addOps o ops

/-- `sureLoopS` at a block that is no soft label (`sof` is `~`, the moves go to the block itself). -/
def sureLoopG (o : Nat) : Option (Nat × Nat × Nat) → Nat → Need → Need → CM TM Unit
  | up, _, Need.none, tgt => sureNoneG o up tgt
  | _, _, Need.lax _ _ _ _, _ => crashM
  | _, _, Need.this r, tgt => do let ops ← kernNeed r tgt; addOps o ops
  | up, x, Need.pair p q, tgt =>
      match tgt with
      | Need.none => pure ()
      | Need.lax g r th tt => do
          addOps o (laxPartsOps g r)
          sureLoopG o (upDownS up 2) (xDown Option.none x 2) p th
          sureLoopG o (upDownS up 3) (xDown Option.none x 3) q tt
      | Need.pair tp tq => do
          sureLoopG o (upDownS up 2) (xDown Option.none x 2) p tp
          sureLoopG o (upDownS up 3) (xDown Option.none x 3) q tq
      | _ => sureNoneG o up tgt
  | _, x, Need.both r h t, tgt =>
      match tgt with
      | Need.none => pure ()
      | Need.this d => if r = d then crashM else addOps o [Pole.mov r d]
      | Need.lax g d th tt => addOps o (laxWholeOps r g d th tt)
      | Need.pair tp tq => do
          sureLoopG o (some (r, 2, x)) (xDown Option.none x 2) h tp
          sureLoopG o (some (r, 3, x)) (xDown Option.none x 3) t tq
      | Need.both d th tt =>
          if r = d then crashM else do
            addOps o [Pole.mov r d]
            sureLoopG o (some (r, 2, x)) (xDown Option.none x 2) h th
            sureLoopG o (some (r, 3, x)) (xDown Option.none x 3) t tt

/-- **The gate of `+coerce-lazy` at a block**: `+coerce-sure` (Hoon line 6790) where the block is no soft
label. -/
def coerceGate (ned : Need) (less : Cape) (o : Nat) (sur : Sure LS) : CM TM Unit := do
  let lok ← (fun g => (coerceLok sur.lok less ned).map fun l => (l, g) : CM TM LS)
  let (opn, pre) := laxOpen ned sur.ned (looks lok)
  let (tgt, lop) ← sureRequireLook ⟨opn, lok⟩
  addOps o (pre ++ lop)
  sureLoopG o Option.none 1 ned tgt

theorem liftS_pure' {α : Type} (a : α) : liftS (pure a : CM TM α) = (pure a : CMS TM α) := by
  funext s; rfl

theorem liftS_crash' {α : Type} : liftS (crashM : CM TM α) = (crashS : CMS TM α) := by
  funext s; rfl

theorem bindC_mk {α β : Type} {x : CM TM α} {f : α → CM TM β} {g g1 : Gen TM} {a : α} {r : β × Gen TM}
    (h1 : x g = some (a, g1)) (h2 : f a g1 = some r) : (x >>= f) g = some r := by
  show (x g).bind (fun p => f p.1 p.2) = some r
  rw [h1]; exact h2

theorem sureNoneS_block (o : Nat) (up : Option (Nat × Nat × Nat)) (tgt : Need) :
    sureNoneS o Option.none up tgt = (liftS (sureNoneG o up tgt) : CMS TM Unit) := by
  unfold sureNoneS sureNoneG
  by_cases ht : tgt = Need.none
  · rw [if_pos ht, if_pos ht, liftS_pure']
  · rw [if_neg ht, if_neg ht]
    cases up with
    | none => exact liftS_crash'.symm
    | some u => obtain ⟨r, a, pos⟩ := u; rfl

/-- **`sure-loop` at a block is its copy in `CM`.** -/
theorem sureLoopS_block (o : Nat) : ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat) (tgt : Need),
    sureLoopS o o Option.none up x nd tgt = (liftS (sureLoopG o up x nd tgt) : CMS TM Unit)
  | Need.none, up, x, tgt => by
    simp only [sureLoopS, sureLoopG]
    exact sureNoneS_block o up tgt
  | Need.lax _ _ _ _, up, x, tgt => by
    simp only [sureLoopS, sureLoopG]
    exact liftS_crash'.symm
  | Need.this r, up, x, tgt => by
    simp only [sureLoopS, sureLoopG]
  | Need.pair p q, up, x, tgt => by
    cases tgt with
    | none => simp only [sureLoopS, sureLoopG]; exact (liftS_pure' ()).symm
    | this d => simp only [sureLoopS, sureLoopG]; exact sureNoneS_block o up _
    | both d th tt => simp only [sureLoopS, sureLoopG]; exact sureNoneS_block o up _
    | pair tp tq =>
      simp only [sureLoopS, sureLoopG, liftS_bind]
      rw [sureLoopS_block o p, sureLoopS_block o q]
    | lax g r th tt =>
      simp only [sureLoopS, sureLoopG, liftS_bind]
      rw [sureLoopS_block o p, sureLoopS_block o q]
  | Need.both r hh t, up, x, tgt => by
    cases tgt with
    | none => simp only [sureLoopS, sureLoopG]; exact (liftS_pure' ()).symm
    | this d =>
      simp only [sureLoopS, sureLoopG]
      by_cases hrd : r = d
      · rw [if_pos hrd, if_pos hrd]; exact liftS_crash'.symm
      · rw [if_neg hrd, if_neg hrd]
    | lax g d th tt => simp only [sureLoopS, sureLoopG]
    | pair tp tq =>
      simp only [sureLoopS, sureLoopG]
      rw [if_neg (by simp [askWhole])]
      simp only [liftS_bind]
      rw [sureLoopS_block o hh, sureLoopS_block o t]
    | both d th tt =>
      simp only [sureLoopS, sureLoopG]
      by_cases hrd : r = d
      · rw [if_pos hrd, if_pos hrd]; exact liftS_crash'.symm
      · rw [if_neg hrd, if_neg hrd, if_neg (by simp [askWhole])]
        simp only [liftS_bind]
        rw [sureLoopS_block o hh, sureLoopS_block o t]

/-- **`+coerce-sure` at a block that is no soft label is the gate.** -/
theorem coerceLazyS_block {ned : Need} {o : Nat} {sur : Sure LS} {less : Cape} {s s' : GenSf TM}
    (hp : HoonMap.get s.sofp o = none) (h : coerceLazyS ned o sur less s = some ((), s')) :
    ∃ g', coerceGate ned less o sur s.g = some ((), g') ∧ s' = ⟨g', s.soft, s.sofp⟩ := by
  unfold coerceLazyS at h
  obtain ⟨sof, s0, h0, ha⟩ := bindS_some h
  have h0' : some (HoonMap.get s.sofp o, s) = some (sof, s0) := h0
  rw [hp] at h0'
  cases h0'
  obtain ⟨sane, s1, h1, hb⟩ := bindS_some ha
  have hs := pureS_some h1
  rw [hs.1, hs.2] at hb
  simp only [Bool.not_true, Bool.false_eq_true, if_false] at hb
  obtain ⟨lok, s2, h2, hc⟩ := bindS_some hb
  obtain ⟨g2, h2', e2⟩ := liftS_some h2
  rw [e2] at hc
  cases hop : laxOpen ned sur.ned (looks lok) with
  | mk opn pre =>
  rw [hop] at hc
  dsimp only at hc
  obtain ⟨⟨tgt, lop⟩, s3, h3, hd⟩ := bindS_some hc
  obtain ⟨g3, h3', e3⟩ := liftS_some h3
  rw [e3] at hd
  dsimp only at hd
  rw [if_neg (by simp)] at hd
  obtain ⟨u4, s4, h4, he⟩ := bindS_some hd
  obtain ⟨g4, h4', e4⟩ := liftS_some h4
  rw [e4, sureLoopS_block] at he
  obtain ⟨g5, h5, e5⟩ := liftS_some he
  refine ⟨g5, bindC_mk h2' ?_, e5⟩
  show (match laxOpen ned sur.ned (looks lok) with
    | (opn, pre) => (do
      let (tgt, lop) ← sureRequireLook ⟨opn, lok⟩
      addOps o (pre ++ lop)
      sureLoopG o Option.none 1 ned tgt : CM TM Unit)) g2 = some ((), g5)
  rw [hop]
  exact bindC_mk h3' (bindC_mk h4' h5)

theorem walkEntsS_block {ned : Need} {less : Cape} : ∀ (L : List (LazyEnt LS)) (s s' : GenSf TM),
    (∀ e ∈ L, HoonMap.get s.sofp e.o = none) →
    walkEntsS (fun o su => coerceLazyS ned o su less) L s = some ((), s') →
    ∃ g', walkEnts (coerceGate ned less) L s.g = some ((), g') ∧ s' = ⟨g', s.soft, s.sofp⟩
  | [], s, s', _, h => by
    obtain ⟨_, rfl⟩ := pureS_some h
    exact ⟨_, rfl, rfl⟩
  | e :: rest, s, s', hns, h => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
    obtain ⟨g1, e1, rfl⟩ := coerceLazyS_block (hns e (List.mem_cons_self ..)) h1
    obtain ⟨g2, e2, rfl⟩ := walkEntsS_block rest (⟨g1, s.soft, s.sofp⟩ : GenSf TM) s'
      (fun e' he' => hns e' (List.mem_cons_of_mem _ he')) h2
    exact ⟨g2, bindC_mk e1 e2, rfl⟩

/-- **(A) `+coerce-lazy` with no soft label at the `next` and at the entries is `+walk-lazy` with the gate.** -/
theorem coerceLazyLS_block {ned : Need} {less : Cape} {o : Nat} {laz : Lazy LS} {s s' : GenSf TM}
    (hp : HoonMap.get s.sofp o = none) (hns : ∀ e ∈ laz.ents, HoonMap.get s.sofp e.o = none)
    (h : coerceLazyLS ned less o laz s = some ((), s')) :
    ∃ g', walkLazy (coerceGate ned less) o laz s.g = some ((), g') ∧ s' = ⟨g', s.soft, s.sofp⟩ := by
  unfold coerceLazyLS at h
  obtain ⟨u1, s1, h1, h2⟩ := bindS_some h
  obtain ⟨g1, e1, rfl⟩ := coerceLazyS_block hp h1
  obtain ⟨g2, e2, rfl⟩ := walkEntsS_block laz.ents (⟨g1, s.soft, s.sofp⟩ : GenSf TM) s' hns h2
  exact ⟨g2, bindC_mk e1 e2, rfl⟩

end Formalization.SkaModel.RunSpec
