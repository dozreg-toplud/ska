import proofs.Model.Ska.SccLoopSoftTry

/-! # `re-gen` does not fall through `+soft-done`

`softDone_re`: `softDone (softEmit mine) tapS st = some g'` gives `st.g.re ≤ g'.re`.  The text is
`proofs/Sound/Run/SoftKeeps.lean` (`KeepsCD`: `cond.gen` and `drop` are kept) with the kept fact changed to "`re-gen`
does not fall" (`ReLe`): the same closure under `bind`, the same lemma per function of the text of `+soft-emit`, no
hypothesis on the state.  No primitive of the text lowers `re-gen`: `+re` adds one, `+oo` writes `bo`, `+emir` writes
`blocks`.  Used by `proofs/Total/ColPes.lean`: the registers of the baked need stay below `re-gen` up to
`+coerce-soft`. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Lazy

variable {Map : Type → Type} [HoonMap Map]

variable {mine : Formalization.SkaModel.Rets}

/-- The step does not lower `re-gen`. -/
def ReLe {α : Type} (m : CM Map α) : Prop :=
  ∀ g a g', m g = some (a, g') → g.re ≤ g'.re

theorem ReLe.pure {α : Type} (a : α) : ReLe (Map := Map) (Pure.pure a : CM Map α) := fun g a' g' h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; exact Nat.le_refl _

theorem ReLe.bind {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : ReLe m) (hf : ∀ a, ReLe (f a)) :
    ReLe (m >>= f) := fun g b g' h => by
  have h' : (m g).bind (fun p => f p.1 p.2) = some (b, g') := h
  cases hmg : m g with
  | none => rw [hmg] at h'; cases h'
  | some p =>
    rw [hmg] at h'
    exact Nat.le_trans (hm g p.1 p.2 hmg) (hf p.1 p.2 b g' h')

theorem ReLe.crash {α : Type} : ReLe (Map := Map) (crashM : CM Map α) := fun g a g' h => by cases h

theorem ReLe.re : ReLe (Map := Map) (re : CM Map Nat) := fun g a g' h => by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen Map)) = some (a, g') := h
  cases h'; exact Nat.le_succ _

theorem ReLe.oo : ReLe (Map := Map) (oo : CM Map Nat) := fun g a g' h => by
  have h' : some (g.bo, ({ g with bo := g.bo + 1 } : Gen Map)) = some (a, g') := h
  cases h'; exact Nat.le_refl _

theorem ReLe.emir (o : Nat) (b : Blob) : ReLe (Map := Map) (emir o b : CM Map Unit) := fun g a g' h => by
  have h' : some ((), if g.drop then g else ({ g with blocks := HoonMap.put g.blocks o b } : Gen Map)) =
      some (a, g') := h
  cases h'
  by_cases hd : g.drop = true
  · rw [ite_eq_left hd]; exact Nat.le_refl _
  · rw [ite_eq_right hd]; exact Nat.le_refl _

theorem ReLe.emit (b : Blob) : ReLe (Map := Map) (emit b : CM Map Nat) :=
  ReLe.bind ReLe.oo fun o => ReLe.bind (ReLe.emir o b) fun _ => ReLe.pure o

theorem ReLe.get : ReLe (Map := Map) (get : CM Map (Gen Map)) := fun g a g' h => by
  have h' : some (g, g) = some (a, g') := h
  cases h'; exact Nat.le_refl _

/-- A step that reads the state and does not write it. -/
theorem ReLe.read {α : Type} (f : Gen Map → Option α) :
    ReLe (Map := Map) (fun g => (f g).map fun b => (b, g) : CM Map α) := fun g a g' h => by
  cases hf : f g with
  | none => simp [hf] at h
  | some b =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact Nat.le_refl _

theorem ReLe.blobAt (o : Nat) : ReLe (Map := Map) (blobAt o : CM Map Blob) := ReLe.read _

theorem ReLe.hopOf (o : Nat) (body : Bool) : ReLe (Map := Map) (hopOf o body : CM Map (Blob × Jmp)) :=
  fun g a g' h => by
    unfold Comp.hopOf at h
    cases hb : HoonMap.get g.blocks o with
    | none => simp [hb] at h
    | some b =>
      simp only [hb, Option.bind_some] at h
      split at h
      · split at h
        · split at h
          · cases h; exact Nat.le_refl _
          · cases h
        · cases h
      · cases h

/-- One step of the walk over the text. -/
macro "rele_step" : tactic => `(tactic| first
  | exact ReLe.pure _ | exact ReLe.crash | exact ReLe.re | exact ReLe.oo | exact ReLe.emit _
  | exact ReLe.emir _ _ | exact ReLe.get | exact ReLe.blobAt _ | exact ReLe.hopOf _ _
  | assumption | refine ReLe.bind ?_ (fun _ => ?_) | split)

theorem ReLe.needOrdAllocRegs : ∀ n : NeedOrd, ReLe (Map := Map) (needOrdAllocRegs n : CM Map Need) := by
  intro n
  induction n with
  | none => unfold Comp.needOrdAllocRegs; exact ReLe.pure _
  | this => unfold Comp.needOrdAllocRegs; repeat rele_step
  | pair p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat rele_step
  | both p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat rele_step
  | lax p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat rele_step

theorem ReLe.monoTryLoop (fail : Nat) : ∀ (ned : Need) (r o : Nat),
    ReLe (Map := Map) (monoTryLoop fail ned r o : CM Map Nat) := by
  intro ned
  induction ned with
  | none => intro r o; unfold Comp.monoTryLoop; exact ReLe.pure _
  | lax _ _ _ _ => intro r o; unfold Comp.monoTryLoop; exact ReLe.crash
  | this rn => intro r o; unfold Comp.monoTryLoop; repeat rele_step
  | pair h t ihh iht =>
    intro r o; unfold Comp.monoTryLoop
    repeat (first | exact ihh _ _ | exact iht _ _ | rele_step)
  | both rn h t ihh iht =>
    intro r o; unfold Comp.monoTryLoop
    repeat (first | exact ihh _ _ | exact iht _ _ | rele_step)

theorem ReLe.monoTryCall (ned : Need) (opt sub pes : Nat) :
    ReLe (Map := Map) (monoTryCall ned opt sub pes : CM Map Nat) := ReLe.monoTryLoop pes ned sub opt

theorem ReLe.softConsM (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock),
    ReLe (Map := Map) (softConsM tom ned axe k : CM Map (List SoftWalk × List Pole × Nat)) := by
  intro ned
  induction ned with
  | none => intro axe k; unfold Comp.softConsM; repeat rele_step
  | lax _ _ _ _ => intro axe k; unfold Comp.softConsM; repeat rele_step
  | this r => intro axe k; unfold Comp.softConsM; repeat rele_step
  | both r h t _ _ => intro axe k; unfold Comp.softConsM; repeat rele_step
  | pair h t ihh iht =>
    intro axe k; unfold Comp.softConsM
    repeat (first | exact ihh _ _ | exact iht _ _ | rele_step)

theorem ReLe.softWalkM : ∀ (ned : Need) (src : Nat) (k : Sock) (res nxt : Nat),
    ReLe (Map := Map) (Comp.softWalkM src ned k res nxt : CM Map Nat) := by
  intro ned
  induction ned with
  | none => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | rele_step)
  | lax _ _ _ _ => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | rele_step)
  | this r => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | rele_step)
  | both r h t _ _ => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | rele_step)
  | pair h t ihh iht =>
    intro src k res nxt; unfold Comp.softWalkM
    repeat (first | exact ihh _ _ _ _ | exact iht _ _ _ _ | rele_step)

theorem ReLe.softWalksM : ∀ (wal : List SoftWalk) (nxt : Nat),
    ReLe (Map := Map) (Comp.softWalksM wal nxt : CM Map Nat) := by
  intro wal
  induction wal with
  | nil => intro nxt; exact ReLe.pure nxt
  | cons j wal ih =>
    intro nxt
    show ReLe (List.foldrM (fun (j : SoftWalk) n => Comp.softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt (j :: wal))
    rw [List.foldrM_cons]
    exact ReLe.bind (ih nxt) fun n => ReLe.softWalkM _ _ _ _ _

theorem ReLe.softCutM (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need) (src x node pre : Nat)
    (got : SoftGot) (chk : SoftChk),
    ReLe (Map := Map) (softCutM sur k org src ned x node pre got chk :
      CM Map (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk)) := by
  intro ned
  induction ned with
  | none => intro src x node pre got chk; unfold Comp.softCutM; exact ReLe.pure _
  | lax _ _ _ _ => intro src x node pre got chk; unfold Comp.softCutM; exact ReLe.crash
  | this r => intro src x node pre got chk; unfold Comp.softCutM; repeat rele_step
  | pair h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | rele_step)
  | both r h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | rele_step)

theorem ReLe.softCutsM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)),
    ReLe (Map := Map) (softCutsM axs sur k reqs got chk acc : CM Map (List Pole × List (Nat × Nat × Need))) := by
  intro reqs
  induction reqs with
  | nil => intro got chk acc; unfold Comp.softCutsM; exact ReLe.pure _
  | cons q rest ih =>
    intro got chk acc
    obtain ⟨src, ned, node, pre⟩ := q
    unfold Comp.softCutsM
    repeat (first | exact ih _ _ _ | exact ReLe.softCutM _ _ _ _ _ _ _ _ _ _ | rele_step)

theorem ReLe.softTry (src : Nat) (ned : Need) (pre f nxt : Nat) :
    ReLe (Map := Map) (softTry src ned pre f nxt : CM Map Nat) := by
  unfold Comp.softTry
  repeat (first | exact ReLe.needOrdAllocRegs _ | exact ReLe.monoTryCall _ _ _ _ | rele_step)

theorem ReLe.reN : ∀ n : Nat, ReLe (Map := Map) (reN n : CM Map (List Nat)) := by
  intro n
  induction n with
  | zero => unfold Comp.reN; exact ReLe.pure _
  | succ n ih => unfold Comp.reN; repeat rele_step

theorem ReLe.softFlagLoop (f0 : Nat) : ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat),
    ReLe (Map := Map) (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) := by
  intro tops
  induction tops with
  | nil => intro fla nxt; unfold Comp.softFlagLoop; exact ReLe.pure _
  | cons t tops ih =>
    intro fla nxt
    obtain ⟨q, r, ned⟩ := t
    cases fla with
    | nil => unfold Comp.softFlagLoop; exact ReLe.crash
    | cons fl fla =>
      unfold Comp.softFlagLoop
      repeat (first | exact ih _ _ | exact ReLe.softTry _ _ _ _ _ | rele_step)

theorem ReLe.softFlag (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) : ReLe (Map := Map) (softFlag s ops tries ht lt fail : CM Map Nat) := by
  unfold Comp.softFlag
  repeat (first | exact ReLe.reN _ | exact ReLe.softFlagLoop _ _ _ _ | rele_step)

theorem ReLe.softEmitMean (aux : Option Noun) (out : Nat) (flag : Nat → CM Map Nat)
    (wal : List SoftWalk) (kon : List Pole) (rub : Nat) (hf : ∀ fail, ReLe (flag fail)) :
    ReLe (Map := Map) (softEmitMean aux out flag wal kon rub : CM Map Unit) := by
  unfold Comp.softEmitMean
  repeat (first | exact hf _ | exact ReLe.softWalksM _ _ | rele_step)

theorem ReLe.foldlM {α β : Type} (f : β → α → CM Map β) (hf : ∀ b a, ReLe (f b a)) :
    ∀ (l : List α) (b : β), ReLe (Map := Map) (l.foldlM f b) := by
  intro l
  induction l with
  | nil => intro b; exact ReLe.pure b
  | cons a l ih =>
    intro b
    rw [List.foldlM_cons]
    exact ReLe.bind (hf b a) fun b' => ih b'

theorem ReLe.liftO {α : Type} (x : Option α) : ReLe (Map := Map) (liftO x : CM Map α) := by
  cases x with
  | none => exact ReLe.crash
  | some a => exact ReLe.pure a

theorem ReLe.regsN : ∀ n : Nat, ReLe (Map := Map) (regsN n : CM Map (List Nat)) := by
  intro n
  induction n with
  | zero => unfold Comp.regsN; exact ReLe.pure _
  | succ n ih => unfold Comp.regsN; repeat rele_step

theorem ReLe.retsRegs (ret : Rets) : ReLe (Map := Map) (retsRegs ret : CM Map (List Nat)) := ReLe.regsN _

theorem ReLe.lest (l : List Nat) : ReLe (Map := Map) (lest l : CM Map (Nat × List Nat)) := by
  cases l with
  | nil => exact ReLe.crash
  | cons r rs => exact ReLe.pure _

theorem ReLe.conv : ∀ (ret : Rets) (r : Nat) (v : List Nat), ReLe (Map := Map) (conv r ret v : CM Map (List Pole)) := by
  intro ret
  induction ret with
  | one =>
    intro r v
    cases v with
    | nil => exact ReLe.crash
    | cons x xs => exact ReLe.pure _
  | pair p q ihp ihq =>
    intro r v; unfold Comp.conv
    repeat (first | exact ihp _ _ | exact ihq _ _ | rele_step)

theorem ReLe.softBack (mine : Rets) (kon : List Pole) (b : Bell) (rin : Option Ring) (rub : Nat) :
    ReLe (Map := Map) (softBack mine kon b rin rub : CM Map Nat) := by
  unfold Comp.softBack
  repeat (first | exact ReLe.retsRegs _ | exact ReLe.lest _ | exact ReLe.conv _ _ _ | rele_step)

/-- **`+soft-emit` does not lower `re-gen`.**  No hypothesis on the state or on the call. -/
theorem softEmit_re [HoonMapKeys Map] (mine : Rets) (o : Nat) (s : SoftCall) :
    ReLe (Map := Map) (softEmit mine o s : CM Map Unit) := by
  unfold Comp.softEmit
  repeat (first
    | exact ReLe.softBack _ _ _ _ _ | exact ReLe.retsRegs _ | exact ReLe.lest _ | exact ReLe.conv _ _ _
    | exact ReLe.liftO _
    | exact ReLe.softCutsM _ _ _ _ _ _ _ | exact ReLe.softConsM _ _ _ _ | exact ReLe.softFlag _ _ _ _ _ _
    | exact ReLe.softEmitMean _ _ _ _ _ _ (fun _ => ReLe.softFlag _ _ _ _ _ _)
    | exact ReLe.softWalksM _ _
    | exact ReLe.foldlM _ (fun _ _ => ReLe.monoTryCall _ _ _ _) _ _ | rele_step)

/-- The fold of `+soft-done` does not lower `re-gen`, for every model `E` of `+soft-emit` that does not. -/
theorem softDoneL_re (E : Nat → SoftCall → CM Map Unit) (hE : ∀ o s, ReLe (E o s)) :
    ∀ l : List (Nat × SoftCall), ReLe (Map := Map) (softDoneL E l : CM Map Unit) := by
  intro l
  induction l with
  | nil => unfold Comp.softDoneL; exact ReLe.pure _
  | cons x rest ih =>
    obtain ⟨o, s⟩ := x
    unfold Comp.softDoneL
    exact ReLe.bind (hE o s) fun _ => ih

/-- **`+soft-done` does not lower `re-gen`.** -/
theorem softDone_re [HoonMapKeys Map] (tapS : Map SoftCall → List (Nat × SoftCall)) {st : GenSf Map}
    {g' : Gen Map} (h : softDone (softEmit mine) tapS st = some g') : st.g.re ≤ g'.re := by
  unfold Comp.softDone at h
  by_cases hd : st.g.drop = true
  · rw [ite_eq_left hd] at h; cases h; exact Nat.le_refl _
  · rw [ite_eq_right hd] at h
    cases hl : softDoneL (softEmit mine) (tapS st.soft) st.g with
    | none => rw [hl] at h; cases h
    | some p =>
      rw [hl] at h
      cases h
      exact softDoneL_re (softEmit mine) (softEmit_re mine) _ st.g p.1 p.2 hl

end Formalization.SkaModel.Total
