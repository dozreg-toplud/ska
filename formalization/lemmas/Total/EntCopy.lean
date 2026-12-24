import lemmas.Total.RetCopy
import lemmas.Total.FinKeep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Track TOT, run thirteen: the block that `+copy` hands back is no target

Toward (ENTRY-RUN) of `EntCoerce.lean`; this file is in front of the case lemmas (`RetCons.lean` on).  Every case of `+run` but `%0`, `%1`, `%7`, `%3`, `%4`, the static
`%11` and a `%11` that is no hint ends with `+copy` (the text `stepS` of `RetRun.lean`; `callLS` and `sixNextSimpleCS` of
`lemmas/Run/Model/Ska/SccLoopSoft.lean` in every branch), and `+copy` hands back a block it has just made with
`+emit`, then only puts ops into blocks (`+copy-lazy`).  So the block handed back is the label `bo-gen` of the
state in front of `+copy`, and behind it nothing jumps there, where every jump of the state in front went to a
block below `bo-gen` ((TERM)).

* `emit_tgt`: `+emit` makes the label `bo-gen`; a target behind it was a target or is one of the new block.
* `finS_copyLazyLS`: `+copy-lazy` makes no block and keeps every terminator (the text, no hypothesis).
* **`copyLS_tgt`**, **`copyLS_head`**: the two facts about `+copy`.

Rows of run W4 (`T/harness`, ht1, both modes): `totEntNewest` (a block handed back that is new is the newest
label behind the run) 0 false of 87,933 sub-runs.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-- **`+emit`**: the label is `bo-gen`, one label is made, and a target behind it was a target or is a target of
the new block. -/
theorem emit_tgt {b : Blob} {g g' : Gen TM} {o : Nat} (h : (emit b : CM TM Nat) g = some (o, g')) :
    o = g.bo ∧ g'.bo = g.bo + 1 ∧
      ∀ t, Tgt g'.blocks t → Tgt g.blocks t ∨
        (g.drop = false ∧ (t ∈ finTargets b.fin ∨ bomLabel b.fin = some t)) := by
  have e : (emit b : CM TM Nat) g = some (g.bo, if g.drop = true then { g with bo := g.bo + 1 }
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b }) := rfl
  rw [e] at h
  cases h
  refine ⟨rfl, by split <;> rfl, fun t ht => ?_⟩
  by_cases hd : g.drop = true
  · rw [if_pos hd] at ht; exact Or.inl ht
  · rw [if_neg hd] at ht
    obtain ⟨k, bk, hk, hj⟩ := ht
    have hk' : HoonMap.get (HoonMap.put g.blocks g.bo b) k = some bk := hk
    rw [HoonMap.get_put] at hk'
    by_cases e : k = g.bo
    · rw [if_pos e] at hk'; cases hk'; exact Or.inr ⟨by simpa using hd, hj⟩
    · rw [if_neg e] at hk'; exact Or.inl ⟨k, bk, hk', hj⟩

/-- `+copy-need-make-ops` writes no block (`copyNeed_keeps`: it moves only `re-gen`). -/
theorem finC_copyNeed (l r : Need) (ops : List Pole) : FinC (copyNeed l r ops : CM TM (Need × List Pole)) := by
  intro g a g' h
  obtain ⟨x, g1, e, ⟨n, -, rfl⟩, -⟩ := copyNeed_keeps l r ops g
  rw [e] at h
  cases h
  exact SameFin.refl _

macro "fins0" : tactic => `(tactic| first
  | exact FinS.pure _ | exact FinS.crash | refine FinS.bind ?_ (fun _ => ?_) | split)

theorem finC_const {α : Type} (x : Option α) : FinC (fun g => x.map fun a => (a, g) : CM TM α) := by
  intro g a g' h
  cases x with
  | none => cases h
  | some v => cases h; exact SameFin.refl _

theorem finC_none {α : Type} : FinC (fun _ => Option.none : CM TM α) := fun g a g' h => by cases h

/-- The gate of the `spin` of `+copy-lazy` keeps every terminator. -/
theorem finC_mergeEnt (idx : TM (LazyEnt LS)) (e : LazyEnt LS) : FinC (mergeEnt idx e : CM TM (LazyEnt LS)) := by
  unfold mergeEnt
  split
  · exact FinC.pure _
  · split
    · exact finC_none
    · refine FinC.bind (finC_copyNeed _ _ _) fun x => ?_
      obtain ⟨ned, ops⟩ := x
      exact FinC.bind (FinC.addOps _ _) fun _ => finC_const _

theorem finS_mergeEntS (idx : TM (LazyEnt LS)) (e : LazyEnt LS) :
    FinS (mergeEntS idx e : CMS TM (LazyEnt LS)) := by
  unfold mergeEntS
  split
  · exact FinS.pure _
  · refine FinS.bind (FinS.sofpGet _) fun sof => ?_
    split
    · exact FinS.crash
    · exact FinS.liftS (finC_mergeEnt idx e)

theorem finS_mergeEntsS (idx : TM (LazyEnt LS)) : ∀ l : List (LazyEnt LS),
    FinS (mergeEntsS idx l : CMS TM (List (LazyEnt LS)))
  | [] => FinS.pure _
  | e :: rest => FinS.bind (finS_mergeEntS idx e) fun _ => FinS.bind (finS_mergeEntsS idx rest) fun _ => FinS.pure _

/-- **`+copy-lazy` makes no block and keeps every terminator.** -/
theorem finS_copyLazyLS (o : Nat) (first second : Lazy LS) :
    FinS (copyLazyLS o first second : CMS TM (Lazy LS)) := by
  unfold copyLazyLS
  refine FinS.bind (FinS.liftS (finC_copyNeed _ _ _)) fun x => ?_
  obtain ⟨ned, ops⟩ := x
  refine FinS.bind (FinS.addOps _ _) fun _ => ?_
  repeat (first | exact finS_mergeEntsS _ _ | fins0 | dsimp only)

/-- **`+copy`**: the block handed back is the label `bo-gen` of the state in front, and a target behind `+copy`
was a target in front of it or is the block that the new block hops to. -/
theorem copyLS_tgt {first : NextL LS} {second : Lazy LS} {s s' : GenSf TM} {r : NextL LS}
    (h : (copyLS first second : CMS TM (NextL LS)) s = some (r, s')) :
    r.th = jmp0 s.g.bo ∧ ∀ t, Tgt s'.g.blocks t → Tgt s.g.blocks t ∨ t = first.th.there := by
  have h1 : ((emit ⟨[], [], Termin.hop first.th⟩ : CM TM Nat) s.g).bind (fun p =>
      ((copyLazyLS p.1 first.laz second : CMS TM (Lazy LS)) { s with g := p.2 }).bind fun q =>
        some ((⟨q.1, jmp0 p.1⟩ : NextL LS), q.2)) = some (r, s') := by
    rw [← h]
    unfold copyLS
    cases he : (emit ⟨[], [], Termin.hop first.th⟩ : CM TM Nat) s.g <;>
      simp [bind, StateT.bind, Comp.liftS, he, Pure.pure, StateT.pure]
  cases he : (emit ⟨[], [], Termin.hop first.th⟩ : CM TM Nat) s.g with
  | none => rw [he] at h1; cases h1
  | some p =>
    rw [he] at h1
    obtain ⟨o, g1⟩ := p
    have h2 : ((copyLazyLS o first.laz second : CMS TM (Lazy LS)) { s with g := g1 }).bind (fun q =>
        some ((⟨q.1, jmp0 o⟩ : NextL LS), q.2)) = some (r, s') := h1
    cases hc : (copyLazyLS o first.laz second : CMS TM (Lazy LS)) { s with g := g1 } with
    | none => rw [hc] at h2; cases h2
    | some q =>
      rw [hc] at h2
      cases h2
      obtain ⟨eo, ebo, ht⟩ := emit_tgt he
      have F : SameFin g1.blocks q.2.g.blocks := finS_copyLazyLS o first.laz second _ q.1 q.2 hc
      refine ⟨by rw [eo], fun t ht' => ?_⟩
      rcases ht t (F.tgt ht') with h0 | ⟨-, h0 | h0⟩
      · exact Or.inl h0
      · exact Or.inr (by simpa [finTargets, jmpsOf] using h0)
      · exact absurd h0 (by simp [bomLabel])

/-- (TERM) of a state: every target is a block, so a label below `bo-gen`. -/
theorem tgt_lt {g : Gen TM} (h : TermOK g) {t : Nat} (ht : Tgt g.blocks t) : t < g.bo := by
  obtain ⟨k, b, hb, hj⟩ := ht
  have F := h.loc.fin k b hb
  have hs : (HoonMap.get g.blocks t).isSome = true := hj.elim (F.tgt t) (F.bom t)
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hs
  exact (h.loc.lab t b' hb').2

/-- **`+emit` of a well formed block at a state with (TERM)**: the new label is no target behind it. -/
theorem emit_head {b : Blob} {g g' : Gen TM} {o : Nat} (h : (emit b : CM TM Nat) g = some (o, g'))
    (ht : TermOK g) (hf : FinB g b) : ¬ Tgt g'.blocks g.bo := by
  obtain ⟨-, -, hT⟩ := emit_tgt h
  intro hx
  rcases hT _ hx with h0 | ⟨hd, h0⟩
  · exact Nat.lt_irrefl _ (tgt_lt ht h0)
  · have hk : FinOK g.blocks b.fin := hf.resolve_left (by rw [hd]; simp)
    have hs : (HoonMap.get g.blocks g.bo).isSome = true := h0.elim (hk.tgt _) (hk.bom _)
    rw [ht.fresh (Nat.le_refl _)] at hs
    cases hs

theorem emitS_head {b : Blob} {s s' : GenSf TM} {o : Nat}
    (h : (Comp.liftS (emit b) : CMS TM Nat) s = some (o, s')) (ht : TermOK s.g) (hf : FinB s.g b) :
    ¬ Tgt s'.g.blocks s.g.bo := by
  have h' : ((emit b : CM TM Nat) s.g).map (fun p => (p.1, ({ s with g := p.2 } : GenSf TM))) = some (o, s') := h
  cases he : (emit b : CM TM Nat) s.g with
  | none => rw [he] at h'; cases h'
  | some p => rw [he] at h'; cases h'; exact emit_head he ht hf

/-- **The block that `+copy` hands back is no target**, from (TERM) of the state in front of `+copy` and a jump
of the first need that goes below `bo-gen`: it is the label `bo-gen` of that state. -/
theorem copyLS_head {first : NextL LS} {second : Lazy LS} {s s' : GenSf TM} {r : NextL LS}
    (h : (copyLS first second : CMS TM (NextL LS)) s = some (r, s')) (ht : TermOK s.g)
    (hf : first.th.there < s.g.bo) : r.th.there = s.g.bo ∧ ¬ Tgt s'.g.blocks r.th.there := by
  obtain ⟨e, hT⟩ := copyLS_tgt h
  have e' : r.th.there = s.g.bo := by rw [e]; rfl
  refine ⟨e', fun hx => ?_⟩
  rw [e'] at hx
  rcases hT _ hx with h0 | h0
  · exact Nat.lt_irrefl _ (tgt_lt ht h0)
  · omega

/-- **`copyLS_keeps` with the block handed back**: it is the label `bo-gen` of the state in front, and no target
behind `+copy`. -/
theorem copyLS_keepsH {first : NextL LS} {second : Lazy LS} {s : GenSf TM} (hf : Fresh s)
    (h1 : GoalOK s first.laz) (h2 : GoalOK s second) (hs : SoftApart s first.laz.ents second.ents)
    (ha : ApartT first.laz second) (hth : ThOK s first.th) :
    Ret (copyLS first second : CMS TM (NextL LS)) s (fun r s' => (KeepsL s s' ∧ GoalOK s' r.laz ∧
      (∀ e' ∈ r.laz.ents, ∃ e, (e ∈ first.laz.ents ∨ e ∈ second.ents) ∧ e.o = e'.o ∧ e.way = e'.way) ∧
      (∀ x ∈ lazRegs r.laz, s.g.re ≤ x ∨ x ∈ lazRegs first.laz ∨ x ∈ lazRegs second) ∧ ThOK s' r.th) ∧
      (r.th.there = s.g.bo ∧ ¬ Tgt s'.g.blocks r.th.there)) :=
  (copyLS_keeps hf h1 h2 hs ha hth).of_law fun _ _ e => copyLS_head e hf.term hth.old

end Formalization.SkaModel.Total
