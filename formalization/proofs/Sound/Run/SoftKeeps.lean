import proofs.Model.Ska.SccLoopSoftTry

/-! # Statics of `+soft-done`, part 1: `cond.gen` and `drop` are kept

This file imports the model of `+soft-emit` and no law.

`KeepsCD m` (`Keeps` is a name of `RunOps.lean`): the step `m` of the compile monad leaves `cond.gen` and the flag `drop` as they were.  It is closed
under `bind`; one lemma per function of the text of `+soft-emit` (`softEmit` of `SccLoopSoftTry.lean`), with no
hypothesis on the state; then the fold of `+soft-done`:

* `softEmit_keeps : KeepsCD (softEmit mine o s)`;
* `softDoneL_keeps : KeepsCD (softDoneL (softEmit mine) l)`;
* `softDone_keeps`: `softDone (softEmit mine) tapS st = some g'` gives `g'.cond = st.g.cond` and `g'.drop = st.g.drop`.

No primitive of the text writes `cond.gen` or `drop`: `+re` writes `re`, `+oo` writes `bo`, `+emir` writes
`blocks` (and nothing when dropping). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Lazy

variable {Map : Type → Type} [HoonMap Map]

variable {mine : Formalization.SkaModel.Rets}

/-- The step keeps `cond.gen` and `drop`. -/
def KeepsCD {α : Type} (m : CM Map α) : Prop :=
  ∀ g a g', m g = some (a, g') → g'.cond = g.cond ∧ g'.drop = g.drop

theorem KeepsCD.pure {α : Type} (a : α) : KeepsCD (Map := Map) (Pure.pure a : CM Map α) := fun g a' g' h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; exact ⟨rfl, rfl⟩

theorem KeepsCD.bind {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : KeepsCD m) (hf : ∀ a, KeepsCD (f a)) :
    KeepsCD (m >>= f) := fun g b g' h => by
  have h' : (m g).bind (fun p => f p.1 p.2) = some (b, g') := h
  cases hmg : m g with
  | none => rw [hmg] at h'; cases h'
  | some p =>
    rw [hmg] at h'
    obtain ⟨c1, d1⟩ := hm g p.1 p.2 hmg
    obtain ⟨c2, d2⟩ := hf p.1 p.2 b g' h'
    exact ⟨c2.trans c1, d2.trans d1⟩

theorem KeepsCD.crash {α : Type} : KeepsCD (Map := Map) (crashM : CM Map α) := fun g a g' h => by cases h

theorem KeepsCD.re : KeepsCD (Map := Map) (re : CM Map Nat) := fun g a g' h => by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen Map)) = some (a, g') := h
  cases h'; exact ⟨rfl, rfl⟩

theorem KeepsCD.oo : KeepsCD (Map := Map) (oo : CM Map Nat) := fun g a g' h => by
  have h' : some (g.bo, ({ g with bo := g.bo + 1 } : Gen Map)) = some (a, g') := h
  cases h'; exact ⟨rfl, rfl⟩

theorem KeepsCD.emir (o : Nat) (b : Blob) : KeepsCD (Map := Map) (emir o b : CM Map Unit) := fun g a g' h => by
  have h' : some ((), if g.drop then g else ({ g with blocks := HoonMap.put g.blocks o b } : Gen Map)) =
      some (a, g') := h
  cases h'
  by_cases hd : g.drop = true
  · rw [ite_eq_left hd]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hd]; exact ⟨rfl, rfl⟩

theorem KeepsCD.emit (b : Blob) : KeepsCD (Map := Map) (emit b : CM Map Nat) :=
  KeepsCD.bind KeepsCD.oo fun o => KeepsCD.bind (KeepsCD.emir o b) fun _ => KeepsCD.pure o

theorem KeepsCD.get : KeepsCD (Map := Map) (get : CM Map (Gen Map)) := fun g a g' h => by
  have h' : some (g, g) = some (a, g') := h
  cases h'; exact ⟨rfl, rfl⟩

/-- A step that reads the state and does not write it. -/
theorem KeepsCD.read {α : Type} (f : Gen Map → Option α) :
    KeepsCD (Map := Map) (fun g => (f g).map fun b => (b, g) : CM Map α) := fun g a g' h => by
  cases hf : f g with
  | none => simp [hf] at h
  | some b =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem KeepsCD.blobAt (o : Nat) : KeepsCD (Map := Map) (blobAt o : CM Map Blob) := KeepsCD.read _

theorem KeepsCD.hopOf (o : Nat) (body : Bool) : KeepsCD (Map := Map) (hopOf o body : CM Map (Blob × Jmp)) :=
  fun g a g' h => by
    unfold Comp.hopOf at h
    cases hb : HoonMap.get g.blocks o with
    | none => simp [hb] at h
    | some b =>
      simp only [hb, Option.bind_some] at h
      split at h
      · split at h
        · split at h
          · cases h; exact ⟨rfl, rfl⟩
          · cases h
        · cases h
      · cases h

/-- One step of the walk over the text. -/
macro "keeps_step" : tactic => `(tactic| first
  | exact KeepsCD.pure _ | exact KeepsCD.crash | exact KeepsCD.re | exact KeepsCD.oo | exact KeepsCD.emit _
  | exact KeepsCD.emir _ _ | exact KeepsCD.get | exact KeepsCD.blobAt _ | exact KeepsCD.hopOf _ _
  | assumption | refine KeepsCD.bind ?_ (fun _ => ?_) | split)

theorem KeepsCD.needOrdAllocRegs : ∀ n : NeedOrd, KeepsCD (Map := Map) (needOrdAllocRegs n : CM Map Need) := by
  intro n
  induction n with
  | none => unfold Comp.needOrdAllocRegs; exact KeepsCD.pure _
  | this => unfold Comp.needOrdAllocRegs; repeat keeps_step
  | pair p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat keeps_step
  | both p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat keeps_step
  | lax p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat keeps_step

theorem KeepsCD.monoTryLoop (fail : Nat) : ∀ (ned : Need) (r o : Nat),
    KeepsCD (Map := Map) (monoTryLoop fail ned r o : CM Map Nat) := by
  intro ned
  induction ned with
  | none => intro r o; unfold Comp.monoTryLoop; exact KeepsCD.pure _
  | lax _ _ _ _ => intro r o; unfold Comp.monoTryLoop; exact KeepsCD.crash
  | this rn => intro r o; unfold Comp.monoTryLoop; repeat keeps_step
  | pair h t ihh iht =>
    intro r o; unfold Comp.monoTryLoop
    repeat (first | exact ihh _ _ | exact iht _ _ | keeps_step)
  | both rn h t ihh iht =>
    intro r o; unfold Comp.monoTryLoop
    repeat (first | exact ihh _ _ | exact iht _ _ | keeps_step)

theorem KeepsCD.monoTryCall (ned : Need) (opt sub pes : Nat) :
    KeepsCD (Map := Map) (monoTryCall ned opt sub pes : CM Map Nat) := KeepsCD.monoTryLoop pes ned sub opt

theorem KeepsCD.softConsM (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock),
    KeepsCD (Map := Map) (softConsM tom ned axe k : CM Map (List SoftWalk × List Pole × Nat)) := by
  intro ned
  induction ned with
  | none => intro axe k; unfold Comp.softConsM; repeat keeps_step
  | lax _ _ _ _ => intro axe k; unfold Comp.softConsM; repeat keeps_step
  | this r => intro axe k; unfold Comp.softConsM; repeat keeps_step
  | both r h t _ _ => intro axe k; unfold Comp.softConsM; repeat keeps_step
  | pair h t ihh iht =>
    intro axe k; unfold Comp.softConsM
    repeat (first | exact ihh _ _ | exact iht _ _ | keeps_step)

theorem KeepsCD.softWalkM : ∀ (ned : Need) (src : Nat) (k : Sock) (res nxt : Nat),
    KeepsCD (Map := Map) (softWalkM src ned k res nxt : CM Map Nat) := by
  intro ned
  induction ned with
  | none => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | keeps_step)
  | lax _ _ _ _ => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | keeps_step)
  | this r => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | keeps_step)
  | both r h t _ _ => intro src k res nxt; unfold Comp.softWalkM; repeat (first | contradiction | keeps_step)
  | pair h t ihh iht =>
    intro src k res nxt; unfold Comp.softWalkM
    repeat (first | exact ihh _ _ _ _ | exact iht _ _ _ _ | keeps_step)

theorem KeepsCD.softWalksM : ∀ (wal : List SoftWalk) (nxt : Nat),
    KeepsCD (Map := Map) (Comp.softWalksM wal nxt : CM Map Nat) := by
  intro wal
  induction wal with
  | nil => intro nxt; exact KeepsCD.pure nxt
  | cons j wal ih =>
    intro nxt
    show KeepsCD (List.foldrM (fun (j : SoftWalk) n => Comp.softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt (j :: wal))
    rw [List.foldrM_cons]
    exact KeepsCD.bind (ih nxt) fun n => KeepsCD.softWalkM _ _ _ _ _

theorem KeepsCD.softCutM (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need) (src x node pre : Nat)
    (got : SoftGot) (chk : SoftChk),
    KeepsCD (Map := Map) (softCutM sur k org src ned x node pre got chk :
      CM Map (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk)) := by
  intro ned
  induction ned with
  | none => intro src x node pre got chk; unfold Comp.softCutM; exact KeepsCD.pure _
  | lax _ _ _ _ => intro src x node pre got chk; unfold Comp.softCutM; exact KeepsCD.crash
  | this r => intro src x node pre got chk; unfold Comp.softCutM; repeat keeps_step
  | pair h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | keeps_step)
  | both r h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | keeps_step)

theorem KeepsCD.softCutsM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)),
    KeepsCD (Map := Map) (softCutsM axs sur k reqs got chk acc : CM Map (List Pole × List (Nat × Nat × Need))) := by
  intro reqs
  induction reqs with
  | nil => intro got chk acc; unfold Comp.softCutsM; exact KeepsCD.pure _
  | cons q rest ih =>
    intro got chk acc
    obtain ⟨src, ned, node, pre⟩ := q
    unfold Comp.softCutsM
    repeat (first | exact ih _ _ _ | exact KeepsCD.softCutM _ _ _ _ _ _ _ _ _ _ | keeps_step)

theorem KeepsCD.softTry (src : Nat) (ned : Need) (pre f nxt : Nat) :
    KeepsCD (Map := Map) (softTry src ned pre f nxt : CM Map Nat) := by
  unfold Comp.softTry
  repeat (first | exact KeepsCD.needOrdAllocRegs _ | exact KeepsCD.monoTryCall _ _ _ _ | keeps_step)

theorem KeepsCD.reN : ∀ n : Nat, KeepsCD (Map := Map) (reN n : CM Map (List Nat)) := by
  intro n
  induction n with
  | zero => unfold Comp.reN; exact KeepsCD.pure _
  | succ n ih => unfold Comp.reN; repeat keeps_step

theorem KeepsCD.softFlagLoop (f0 : Nat) : ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat),
    KeepsCD (Map := Map) (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) := by
  intro tops
  induction tops with
  | nil => intro fla nxt; unfold Comp.softFlagLoop; exact KeepsCD.pure _
  | cons t tops ih =>
    intro fla nxt
    obtain ⟨q, r, ned⟩ := t
    cases fla with
    | nil => unfold Comp.softFlagLoop; exact KeepsCD.crash
    | cons fl fla =>
      unfold Comp.softFlagLoop
      repeat (first | exact ih _ _ | exact KeepsCD.softTry _ _ _ _ _ | keeps_step)

theorem KeepsCD.softFlag (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) : KeepsCD (Map := Map) (softFlag s ops tries ht lt fail : CM Map Nat) := by
  unfold Comp.softFlag
  repeat (first | exact KeepsCD.reN _ | exact KeepsCD.softFlagLoop _ _ _ _ | keeps_step)

theorem KeepsCD.softEmitMean (aux : Option Noun) (out : Nat) (flag : Nat → CM Map Nat)
    (wal : List SoftWalk) (kon : List Pole) (rub : Nat) (hf : ∀ fail, KeepsCD (flag fail)) :
    KeepsCD (Map := Map) (softEmitMean aux out flag wal kon rub : CM Map Unit) := by
  unfold Comp.softEmitMean
  repeat (first | exact hf _ | exact KeepsCD.softWalksM _ _ | keeps_step)

theorem KeepsCD.foldlM {α β : Type} (f : β → α → CM Map β) (hf : ∀ b a, KeepsCD (f b a)) :
    ∀ (l : List α) (b : β), KeepsCD (Map := Map) (l.foldlM f b) := by
  intro l
  induction l with
  | nil => intro b; exact KeepsCD.pure b
  | cons a l ih =>
    intro b
    rw [List.foldlM_cons]
    exact KeepsCD.bind (hf b a) fun b' => ih b'

theorem KeepsCD.liftO {α : Type} (x : Option α) : KeepsCD (Map := Map) (liftO x : CM Map α) := by
  cases x with
  | none => exact KeepsCD.crash
  | some a => exact KeepsCD.pure a

theorem KeepsCD.regsN : ∀ n : Nat, KeepsCD (Map := Map) (regsN n : CM Map (List Nat)) := by
  intro n
  induction n with
  | zero => unfold Comp.regsN; exact KeepsCD.pure _
  | succ n ih => unfold Comp.regsN; repeat keeps_step

theorem KeepsCD.retsRegs (ret : Rets) : KeepsCD (Map := Map) (retsRegs ret : CM Map (List Nat)) := KeepsCD.regsN _

theorem KeepsCD.lest (l : List Nat) : KeepsCD (Map := Map) (lest l : CM Map (Nat × List Nat)) := by
  cases l with
  | nil => exact KeepsCD.crash
  | cons r rs => exact KeepsCD.pure _

theorem KeepsCD.conv : ∀ (ret : Rets) (r : Nat) (v : List Nat), KeepsCD (Map := Map) (conv r ret v : CM Map (List Pole)) := by
  intro ret
  induction ret with
  | one =>
    intro r v
    cases v with
    | nil => exact KeepsCD.crash
    | cons x xs => exact KeepsCD.pure _
  | pair p q ihp ihq =>
    intro r v; unfold Comp.conv
    repeat (first | exact ihp _ _ | exact ihq _ _ | keeps_step)

theorem KeepsCD.softBack (mine : Rets) (kon : List Pole) (b : Bell) (rin : Option Ring) (rub : Nat) :
    KeepsCD (Map := Map) (softBack mine kon b rin rub : CM Map Nat) := by
  unfold Comp.softBack
  repeat (first | exact KeepsCD.retsRegs _ | exact KeepsCD.lest _ | exact KeepsCD.conv _ _ _ | keeps_step)

/-- **`+soft-emit` keeps `cond.gen` and `drop`.**  No hypothesis on the state or on the call. -/
theorem softEmit_keeps [HoonMapKeys Map] (mine : Rets) (o : Nat) (s : SoftCall) :
    KeepsCD (Map := Map) (softEmit mine o s : CM Map Unit) := by
  unfold Comp.softEmit
  repeat (first
    | exact KeepsCD.softBack _ _ _ _ _ | exact KeepsCD.retsRegs _ | exact KeepsCD.lest _ | exact KeepsCD.conv _ _ _
    | exact KeepsCD.liftO _
    | exact KeepsCD.softCutsM _ _ _ _ _ _ _ | exact KeepsCD.softConsM _ _ _ _ | exact KeepsCD.softFlag _ _ _ _ _ _
    | exact KeepsCD.softEmitMean _ _ _ _ _ _ (fun _ => KeepsCD.softFlag _ _ _ _ _ _)
    | exact KeepsCD.softWalksM _ _
    | exact KeepsCD.foldlM _ (fun _ _ => KeepsCD.monoTryCall _ _ _ _) _ _ | keeps_step)

/-- The fold of `+soft-done` keeps `cond.gen` and `drop`, for every model `E` of `+soft-emit` that does. -/
theorem softDoneL_keeps (E : Nat → SoftCall → CM Map Unit) (hE : ∀ o s, KeepsCD (E o s)) :
    ∀ l : List (Nat × SoftCall), KeepsCD (Map := Map) (softDoneL E l : CM Map Unit) := by
  intro l
  induction l with
  | nil => unfold Comp.softDoneL; exact KeepsCD.pure _
  | cons x rest ih =>
    obtain ⟨o, s⟩ := x
    unfold Comp.softDoneL
    exact KeepsCD.bind (hE o s) fun _ => ih

/-- **`+soft-done` keeps `cond.gen` and `drop`.** -/
theorem softDone_keeps [HoonMapKeys Map] (tapS : Map SoftCall → List (Nat × SoftCall)) {st : GenSf Map}
    {g' : Gen Map} (h : softDone (softEmit mine) tapS st = some g') : g'.cond = st.g.cond ∧ g'.drop = st.g.drop := by
  unfold Comp.softDone at h
  by_cases hd : st.g.drop = true
  · rw [ite_eq_left hd] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hd] at h
    cases hl : softDoneL (softEmit mine) (tapS st.soft) st.g with
    | none => rw [hl] at h; cases h
    | some p =>
      rw [hl] at h
      cases h
      exact softDoneL_keeps (softEmit mine) (softEmit_keeps mine) _ st.g p.1 p.2 hl

end Formalization.SkaModel.RunSpec
