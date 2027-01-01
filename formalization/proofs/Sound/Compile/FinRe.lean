import proofs.Sound.Run.SoftKeeps

/-! # `+soft-done` does not lower `re-gen`

The walk of `proofs/Sound/Run/SoftKeeps.lean` over the text of `+soft-emit`, with another predicate: `KeepsRe m`, the
step `m` of the compile monad leaves `re-gen` where it was or above.  The finish needs it to carry "the registers of
`ned-final` are below `re-gen`" from the state after `+coerce-lazy` to the state behind `+soft-done`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Lazy

variable {Map : Type → Type} [HoonMap Map]

variable {mine : Formalization.SkaModel.Rets}

/-- The step does not lower `re-gen`. -/
def KeepsRe {α : Type} (m : CM Map α) : Prop :=
  ∀ g a g', m g = some (a, g') → g.re ≤ g'.re

theorem KeepsRe.pure {α : Type} (a : α) : KeepsRe (Map := Map) (Pure.pure a : CM Map α) := fun g a' g' h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; exact Nat.le_refl _

theorem KeepsRe.bind {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : KeepsRe m) (hf : ∀ a, KeepsRe (f a)) :
    KeepsRe (m >>= f) := fun g b g' h => by
  have h' : (m g).bind (fun p => f p.1 p.2) = some (b, g') := h
  cases hmg : m g with
  | none => rw [hmg] at h'; cases h'
  | some p =>
    rw [hmg] at h'
    exact Nat.le_trans (hm g p.1 p.2 hmg) (hf p.1 p.2 b g' h')

theorem KeepsRe.crash {α : Type} : KeepsRe (Map := Map) (crashM : CM Map α) := fun g a g' h => by cases h

theorem KeepsRe.re : KeepsRe (Map := Map) (re : CM Map Nat) := fun g a g' h => by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen Map)) = some (a, g') := h
  cases h'; exact Nat.le_succ _

theorem KeepsRe.oo : KeepsRe (Map := Map) (oo : CM Map Nat) := fun g a g' h => by
  have h' : some (g.bo, ({ g with bo := g.bo + 1 } : Gen Map)) = some (a, g') := h
  cases h'; exact Nat.le_refl _

theorem KeepsRe.emir (o : Nat) (b : Blob) : KeepsRe (Map := Map) (emir o b : CM Map Unit) := fun g a g' h => by
  have h' : some ((), if g.drop then g else ({ g with blocks := HoonMap.put g.blocks o b } : Gen Map)) =
      some (a, g') := h
  cases h'
  by_cases hd : g.drop = true
  · rw [ite_eq_left hd]; exact Nat.le_refl _
  · rw [ite_eq_right hd]; exact Nat.le_refl _

theorem KeepsRe.emit (b : Blob) : KeepsRe (Map := Map) (emit b : CM Map Nat) :=
  KeepsRe.bind KeepsRe.oo fun o => KeepsRe.bind (KeepsRe.emir o b) fun _ => KeepsRe.pure o

theorem KeepsRe.get : KeepsRe (Map := Map) (get : CM Map (Gen Map)) := fun g a g' h => by
  have h' : some (g, g) = some (a, g') := h
  cases h'; exact Nat.le_refl _

/-- A step that reads the state and does not write it. -/
theorem KeepsRe.read {α : Type} (f : Gen Map → Option α) :
    KeepsRe (Map := Map) (fun g => (f g).map fun b => (b, g) : CM Map α) := fun g a g' h => by
  cases hf : f g with
  | none => simp [hf] at h
  | some b =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact Nat.le_refl _

theorem KeepsRe.blobAt (o : Nat) : KeepsRe (Map := Map) (blobAt o : CM Map Blob) := KeepsRe.read _

theorem KeepsRe.hopOf (o : Nat) (body : Bool) : KeepsRe (Map := Map) (hopOf o body : CM Map (Blob × Jmp)) :=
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
macro "re_step" : tactic => `(tactic| first
  | exact KeepsRe.pure _ | exact KeepsRe.crash | exact KeepsRe.re | exact KeepsRe.oo | exact KeepsRe.emit _
  | exact KeepsRe.emir _ _ | exact KeepsRe.get | exact KeepsRe.blobAt _ | exact KeepsRe.hopOf _ _
  | assumption | refine KeepsRe.bind ?_ (fun _ => ?_) | split)

theorem KeepsRe.needOrdAllocRegs : ∀ n : NeedOrd, KeepsRe (Map := Map) (needOrdAllocRegs n : CM Map Need) := by
  intro n
  induction n with
  | none => unfold Comp.needOrdAllocRegs; exact KeepsRe.pure _
  | this => unfold Comp.needOrdAllocRegs; repeat re_step
  | pair p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat re_step
  | both p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat re_step
  | lax p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat re_step

theorem KeepsRe.monoTryLoop (fail : Nat) : ∀ (ned : Need) (r o : Nat),
    KeepsRe (Map := Map) (monoTryLoop fail ned r o : CM Map Nat) := by
  intro ned
  induction ned with
  | none => intro r o; unfold Comp.monoTryLoop; exact KeepsRe.pure _
  | lax _ _ _ _ => intro r o; unfold Comp.monoTryLoop; exact KeepsRe.crash
  | this rn => intro r o; unfold Comp.monoTryLoop; repeat re_step
  | pair h t ihh iht =>
    intro r o; unfold Comp.monoTryLoop
    repeat (first | exact ihh _ _ | exact iht _ _ | re_step)
  | both rn h t ihh iht =>
    intro r o; unfold Comp.monoTryLoop
    repeat (first | exact ihh _ _ | exact iht _ _ | re_step)

theorem KeepsRe.monoTryCall (ned : Need) (opt sub pes : Nat) :
    KeepsRe (Map := Map) (monoTryCall ned opt sub pes : CM Map Nat) := KeepsRe.monoTryLoop pes ned sub opt

theorem KeepsRe.softConsM (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock),
    KeepsRe (Map := Map) (softConsM tom ned axe k : CM Map (List SoftWalk × List Pole × Nat)) := by
  intro ned
  induction ned with
  | none => intro axe k; unfold Comp.softConsM; repeat re_step
  | lax _ _ _ _ => intro axe k; unfold Comp.softConsM; repeat re_step
  | this r => intro axe k; unfold Comp.softConsM; repeat re_step
  | both r h t _ _ => intro axe k; unfold Comp.softConsM; repeat re_step
  | pair h t ihh iht =>
    intro axe k; unfold Comp.softConsM
    repeat (first | exact ihh _ _ | exact iht _ _ | re_step)

theorem KeepsRe.softWalkM : ∀ (ned : Need) (src : Nat) (k : Sock) (res nxt : Nat),
    KeepsRe (Map := Map) (Comp.softWalkM src ned k res nxt : CM Map Nat) := by
  intro ned
  induction ned with
  | none => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | re_step)
  | lax _ _ _ _ => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | re_step)
  | this r => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | re_step)
  | both r h t _ _ => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | re_step)
  | pair h t ihh iht =>
    intro src k res nxt; unfold Comp.softWalkM
    repeat (first | exact ihh _ _ _ _ | exact iht _ _ _ _ | re_step)

theorem KeepsRe.softWalksM : ∀ (wal : List SoftWalk) (nxt : Nat),
    KeepsRe (Map := Map) (Comp.softWalksM wal nxt : CM Map Nat) := by
  intro wal
  induction wal with
  | nil => intro nxt; exact KeepsRe.pure nxt
  | cons j wal ih =>
    intro nxt
    show KeepsRe (List.foldrM (fun (j : SoftWalk) n => Comp.softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt (j :: wal))
    rw [List.foldrM_cons]
    exact KeepsRe.bind (ih nxt) fun n => KeepsRe.softWalkM _ _ _ _ _

theorem KeepsRe.softCutM (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need) (src x node pre : Nat)
    (got : SoftGot) (chk : SoftChk),
    KeepsRe (Map := Map) (softCutM sur k org src ned x node pre got chk :
      CM Map (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk)) := by
  intro ned
  induction ned with
  | none => intro src x node pre got chk; unfold Comp.softCutM; exact KeepsRe.pure _
  | lax _ _ _ _ => intro src x node pre got chk; unfold Comp.softCutM; exact KeepsRe.crash
  | this r => intro src x node pre got chk; unfold Comp.softCutM; repeat re_step
  | pair h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | re_step)
  | both r h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | re_step)

theorem KeepsRe.softCutsM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)),
    KeepsRe (Map := Map) (softCutsM axs sur k reqs got chk acc : CM Map (List Pole × List (Nat × Nat × Need))) := by
  intro reqs
  induction reqs with
  | nil => intro got chk acc; unfold Comp.softCutsM; exact KeepsRe.pure _
  | cons q rest ih =>
    intro got chk acc
    obtain ⟨src, ned, node, pre⟩ := q
    unfold Comp.softCutsM
    repeat (first | exact ih _ _ _ | exact KeepsRe.softCutM _ _ _ _ _ _ _ _ _ _ | re_step)

theorem KeepsRe.softTry (src : Nat) (ned : Need) (pre f nxt : Nat) :
    KeepsRe (Map := Map) (softTry src ned pre f nxt : CM Map Nat) := by
  unfold Comp.softTry
  repeat (first | exact KeepsRe.needOrdAllocRegs _ | exact KeepsRe.monoTryCall _ _ _ _ | re_step)

theorem KeepsRe.reN : ∀ n : Nat, KeepsRe (Map := Map) (reN n : CM Map (List Nat)) := by
  intro n
  induction n with
  | zero => unfold Comp.reN; exact KeepsRe.pure _
  | succ n ih => unfold Comp.reN; repeat re_step

theorem KeepsRe.softFlagLoop (f0 : Nat) : ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat),
    KeepsRe (Map := Map) (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) := by
  intro tops
  induction tops with
  | nil => intro fla nxt; unfold Comp.softFlagLoop; exact KeepsRe.pure _
  | cons t tops ih =>
    intro fla nxt
    obtain ⟨q, r, ned⟩ := t
    cases fla with
    | nil => unfold Comp.softFlagLoop; exact KeepsRe.crash
    | cons fl fla =>
      unfold Comp.softFlagLoop
      repeat (first | exact ih _ _ | exact KeepsRe.softTry _ _ _ _ _ | re_step)

theorem KeepsRe.softFlag (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) : KeepsRe (Map := Map) (softFlag s ops tries ht lt fail : CM Map Nat) := by
  unfold Comp.softFlag
  repeat (first | exact KeepsRe.reN _ | exact KeepsRe.softFlagLoop _ _ _ _ | re_step)

theorem KeepsRe.softEmitMean (aux : Option Noun) (out : Nat) (flag : Nat → CM Map Nat)
    (wal : List SoftWalk) (kon : List Pole) (rub : Nat) (hf : ∀ fail, KeepsRe (flag fail)) :
    KeepsRe (Map := Map) (softEmitMean aux out flag wal kon rub : CM Map Unit) := by
  unfold Comp.softEmitMean
  repeat (first | exact hf _ | exact KeepsRe.softWalksM _ _ | re_step)

theorem KeepsRe.foldlM {α β : Type} (f : β → α → CM Map β) (hf : ∀ b a, KeepsRe (f b a)) :
    ∀ (l : List α) (b : β), KeepsRe (Map := Map) (l.foldlM f b) := by
  intro l
  induction l with
  | nil => intro b; exact KeepsRe.pure b
  | cons a l ih =>
    intro b
    rw [List.foldlM_cons]
    exact KeepsRe.bind (hf b a) fun b' => ih b'

theorem KeepsRe.liftO {α : Type} (x : Option α) : KeepsRe (Map := Map) (liftO x : CM Map α) := by
  cases x with
  | none => exact KeepsRe.crash
  | some a => exact KeepsRe.pure a

theorem KeepsRe.regsN : ∀ n : Nat, KeepsRe (Map := Map) (regsN n : CM Map (List Nat)) := by
  intro n
  induction n with
  | zero => unfold Comp.regsN; exact KeepsRe.pure _
  | succ n ih => unfold Comp.regsN; repeat re_step

theorem KeepsRe.retsRegs (ret : Rets) : KeepsRe (Map := Map) (retsRegs ret : CM Map (List Nat)) := KeepsRe.regsN _

theorem KeepsRe.lest (l : List Nat) : KeepsRe (Map := Map) (lest l : CM Map (Nat × List Nat)) := by
  cases l with
  | nil => exact KeepsRe.crash
  | cons r rs => exact KeepsRe.pure _

theorem KeepsRe.conv : ∀ (ret : Rets) (r : Nat) (v : List Nat), KeepsRe (Map := Map) (conv r ret v : CM Map (List Pole)) := by
  intro ret
  induction ret with
  | one =>
    intro r v
    cases v with
    | nil => exact KeepsRe.crash
    | cons x xs => exact KeepsRe.pure _
  | pair p q ihp ihq =>
    intro r v; unfold Comp.conv
    repeat (first | exact ihp _ _ | exact ihq _ _ | re_step)

theorem KeepsRe.softBack (mine : Rets) (kon : List Pole) (b : Bell) (rin : Option Ring) (rub : Nat) :
    KeepsRe (Map := Map) (softBack mine kon b rin rub : CM Map Nat) := by
  unfold Comp.softBack
  repeat (first | exact KeepsRe.retsRegs _ | exact KeepsRe.lest _ | exact KeepsRe.conv _ _ _ | re_step)

/-- `+soft-emit` does not lower `re-gen`. -/
theorem softEmit_reLe [HoonMapKeys Map] (mine : Rets) (o : Nat) (s : SoftCall) :
    KeepsRe (Map := Map) (softEmit mine o s : CM Map Unit) := by
  unfold Comp.softEmit
  repeat (first
    | exact KeepsRe.softBack _ _ _ _ _ | exact KeepsRe.retsRegs _ | exact KeepsRe.lest _ | exact KeepsRe.conv _ _ _
    | exact KeepsRe.liftO _
    | exact KeepsRe.softCutsM _ _ _ _ _ _ _ | exact KeepsRe.softConsM _ _ _ _ | exact KeepsRe.softFlag _ _ _ _ _ _
    | exact KeepsRe.softEmitMean _ _ _ _ _ _ (fun _ => KeepsRe.softFlag _ _ _ _ _ _)
    | exact KeepsRe.softWalksM _ _
    | exact KeepsRe.foldlM _ (fun _ _ => KeepsRe.monoTryCall _ _ _ _) _ _ | re_step)


theorem softDoneL_reLe (E : Nat → SoftCall → CM Map Unit) (hE : ∀ o s, KeepsRe (E o s)) :
    ∀ l : List (Nat × SoftCall), KeepsRe (Map := Map) (softDoneL E l : CM Map Unit) := by
  intro l
  induction l with
  | nil => unfold Comp.softDoneL; exact KeepsRe.pure _
  | cons x rest ih =>
    obtain ⟨o, s⟩ := x
    unfold Comp.softDoneL
    exact KeepsRe.bind (hE o s) fun _ => ih

/-- **`+soft-done` does not lower `re-gen`.** -/
theorem softDone_reLe [HoonMapKeys Map] (tapS : Map SoftCall → List (Nat × SoftCall)) {st : GenSf Map}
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
      exact softDoneL_reLe (softEmit mine) (softEmit_reLe mine) _ st.g p.1 p.2 hl

end Formalization.SkaModel.RunSpec
