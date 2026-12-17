import lemmas.Run.Model.Ska.SccLoopSoftTry

/-! # Statics of `+soft-done` for the finish track, part 1: `cond.gen` and `drop` are kept

(Track RN1, twenty-seventh run, Fable 5.2, 2026-12-17.)  This file imports the model of `+soft-emit` and no law.

`Keeps m`: the step `m` of the compile monad leaves `cond.gen` and the flag `drop` as they were.  It is closed
under `bind`; one lemma per function of the text of `+soft-emit` (`softEmit` of `SccLoopSoftTry.lean`), with no
hypothesis on the state; then the fold of `+soft-done`:

* `softEmit_keeps : Keeps (softEmit o s)`;
* `softDoneL_keeps : Keeps (softDoneL softEmit l)`;
* `softDone_keeps`: `softDone softEmit tapS st = some g'` gives `g'.cond = st.g.cond` and `g'.drop = st.g.drop`.

No primitive of the text writes `cond.gen` or `drop`: `+re` writes `re`, `+oo` writes `bo`, `+emir` writes
`blocks` (and nothing when dropping). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- The step keeps `cond.gen` and `drop`. -/
def Keeps {α : Type} (m : CM Map α) : Prop :=
  ∀ g a g', m g = some (a, g') → g'.cond = g.cond ∧ g'.drop = g.drop

theorem Keeps.pure {α : Type} (a : α) : Keeps (Map := Map) (Pure.pure a : CM Map α) := fun g a' g' h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; exact ⟨rfl, rfl⟩

theorem Keeps.bind {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : Keeps m) (hf : ∀ a, Keeps (f a)) :
    Keeps (m >>= f) := fun g b g' h => by
  have h' : (m g).bind (fun p => f p.1 p.2) = some (b, g') := h
  cases hmg : m g with
  | none => rw [hmg] at h'; cases h'
  | some p =>
    rw [hmg] at h'
    obtain ⟨c1, d1⟩ := hm g p.1 p.2 hmg
    obtain ⟨c2, d2⟩ := hf p.1 p.2 b g' h'
    exact ⟨c2.trans c1, d2.trans d1⟩

theorem Keeps.crash {α : Type} : Keeps (Map := Map) (crashM : CM Map α) := fun g a g' h => by cases h

theorem Keeps.re : Keeps (Map := Map) (re : CM Map Nat) := fun g a g' h => by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen Map)) = some (a, g') := h
  cases h'; exact ⟨rfl, rfl⟩

theorem Keeps.oo : Keeps (Map := Map) (oo : CM Map Nat) := fun g a g' h => by
  have h' : some (g.bo, ({ g with bo := g.bo + 1 } : Gen Map)) = some (a, g') := h
  cases h'; exact ⟨rfl, rfl⟩

theorem Keeps.emir (o : Nat) (b : Blob) : Keeps (Map := Map) (emir o b : CM Map Unit) := fun g a g' h => by
  have h' : some ((), if g.drop then g else ({ g with blocks := HoonMap.put g.blocks o b } : Gen Map)) =
      some (a, g') := h
  cases h'
  by_cases hd : g.drop = true
  · rw [if_pos hd]; exact ⟨rfl, rfl⟩
  · rw [if_neg hd]; exact ⟨rfl, rfl⟩

theorem Keeps.emit (b : Blob) : Keeps (Map := Map) (emit b : CM Map Nat) :=
  Keeps.bind Keeps.oo fun o => Keeps.bind (Keeps.emir o b) fun _ => Keeps.pure o

theorem Keeps.get : Keeps (Map := Map) (get : CM Map (Gen Map)) := fun g a g' h => by
  have h' : some (g, g) = some (a, g') := h
  cases h'; exact ⟨rfl, rfl⟩

/-- A step that reads the state and does not write it. -/
theorem Keeps.read {α : Type} (f : Gen Map → Option α) :
    Keeps (Map := Map) (fun g => (f g).map fun b => (b, g) : CM Map α) := fun g a g' h => by
  cases hf : f g with
  | none => simp [hf] at h
  | some b =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem Keeps.blobAt (o : Nat) : Keeps (Map := Map) (blobAt o : CM Map Blob) := Keeps.read _

theorem Keeps.hopOf (o : Nat) (body : Bool) : Keeps (Map := Map) (hopOf o body : CM Map (Blob × Jmp)) :=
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
  | exact Keeps.pure _ | exact Keeps.crash | exact Keeps.re | exact Keeps.oo | exact Keeps.emit _
  | exact Keeps.emir _ _ | exact Keeps.get | exact Keeps.blobAt _ | exact Keeps.hopOf _ _
  | assumption | refine Keeps.bind ?_ (fun _ => ?_) | split)

theorem Keeps.needOrdAllocRegs : ∀ n : NeedOrd, Keeps (Map := Map) (needOrdAllocRegs n : CM Map Need) := by
  intro n
  induction n with
  | none => unfold Comp.needOrdAllocRegs; exact Keeps.pure _
  | this => unfold Comp.needOrdAllocRegs; repeat keeps_step
  | pair p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat keeps_step
  | both p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat keeps_step
  | lax p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat keeps_step

theorem Keeps.monoTryLoop (fail : Nat) : ∀ (ned : Need) (r o : Nat),
    Keeps (Map := Map) (monoTryLoop fail ned r o : CM Map Nat) := by
  intro ned
  induction ned with
  | none => intro r o; unfold Comp.monoTryLoop; exact Keeps.pure _
  | lax _ _ _ _ => intro r o; unfold Comp.monoTryLoop; exact Keeps.crash
  | this rn => intro r o; unfold Comp.monoTryLoop; repeat keeps_step
  | pair h t ihh iht =>
    intro r o; unfold Comp.monoTryLoop
    repeat (first | exact ihh _ _ | exact iht _ _ | keeps_step)
  | both rn h t ihh iht =>
    intro r o; unfold Comp.monoTryLoop
    repeat (first | exact ihh _ _ | exact iht _ _ | keeps_step)

theorem Keeps.monoTryCall (ned : Need) (opt sub pes : Nat) :
    Keeps (Map := Map) (monoTryCall ned opt sub pes : CM Map Nat) := Keeps.monoTryLoop pes ned sub opt

theorem Keeps.softConsM (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock),
    Keeps (Map := Map) (softConsM tom ned axe k : CM Map (List Pole × Nat)) := by
  intro ned
  induction ned with
  | none => intro axe k; unfold Comp.softConsM; repeat keeps_step
  | lax _ _ _ _ => intro axe k; unfold Comp.softConsM; repeat keeps_step
  | this r => intro axe k; unfold Comp.softConsM; repeat keeps_step
  | both r h t _ _ => intro axe k; unfold Comp.softConsM; repeat keeps_step
  | pair h t ihh iht =>
    intro axe k; unfold Comp.softConsM
    repeat (first | exact ihh _ _ | exact iht _ _ | keeps_step)

theorem Keeps.softCutM (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need) (src x node pre : Nat)
    (got : SoftGot) (chk : SoftChk),
    Keeps (Map := Map) (softCutM sur k org src ned x node pre got chk :
      CM Map (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk)) := by
  intro ned
  induction ned with
  | none => intro src x node pre got chk; unfold Comp.softCutM; exact Keeps.pure _
  | lax _ _ _ _ => intro src x node pre got chk; unfold Comp.softCutM; exact Keeps.crash
  | this r => intro src x node pre got chk; unfold Comp.softCutM; repeat keeps_step
  | pair h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | keeps_step)
  | both r h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | keeps_step)

theorem Keeps.softCutsM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)),
    Keeps (Map := Map) (softCutsM axs sur k reqs got chk acc : CM Map (List Pole × List (Nat × Nat × Need))) := by
  intro reqs
  induction reqs with
  | nil => intro got chk acc; unfold Comp.softCutsM; exact Keeps.pure _
  | cons q rest ih =>
    intro got chk acc
    obtain ⟨src, ned, node, pre⟩ := q
    unfold Comp.softCutsM
    repeat (first | exact ih _ _ _ | exact Keeps.softCutM _ _ _ _ _ _ _ _ _ _ | keeps_step)

theorem Keeps.softTry (src : Nat) (ned : Need) (pre f nxt : Nat) :
    Keeps (Map := Map) (softTry src ned pre f nxt : CM Map Nat) := by
  unfold Comp.softTry
  repeat (first | exact Keeps.needOrdAllocRegs _ | exact Keeps.monoTryCall _ _ _ _ | keeps_step)

theorem Keeps.reN : ∀ n : Nat, Keeps (Map := Map) (reN n : CM Map (List Nat)) := by
  intro n
  induction n with
  | zero => unfold Comp.reN; exact Keeps.pure _
  | succ n ih => unfold Comp.reN; repeat keeps_step

theorem Keeps.softFlagLoop (f0 : Nat) : ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat),
    Keeps (Map := Map) (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) := by
  intro tops
  induction tops with
  | nil => intro fla nxt; unfold Comp.softFlagLoop; exact Keeps.pure _
  | cons t tops ih =>
    intro fla nxt
    obtain ⟨q, r, ned⟩ := t
    cases fla with
    | nil => unfold Comp.softFlagLoop; exact Keeps.crash
    | cons fl fla =>
      unfold Comp.softFlagLoop
      repeat (first | exact ih _ _ | exact Keeps.softTry _ _ _ _ _ | keeps_step)

theorem Keeps.softFlag (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) : Keeps (Map := Map) (softFlag s ops tries ht lt fail : CM Map Nat) := by
  unfold Comp.softFlag
  repeat (first | exact Keeps.reN _ | exact Keeps.softFlagLoop _ _ _ _ | keeps_step)

theorem Keeps.softEmitMean (aux : Option (Nat × Noun)) (out plain : Nat) (flag : Nat → CM Map Nat)
    (kon : List Pole) (rub : Nat) (hf : ∀ fail, Keeps (flag fail)) :
    Keeps (Map := Map) (softEmitMean aux out plain flag kon rub : CM Map Unit) := by
  unfold Comp.softEmitMean
  repeat (first | exact hf _ | keeps_step)

theorem Keeps.foldlM {α β : Type} (f : β → α → CM Map β) (hf : ∀ b a, Keeps (f b a)) :
    ∀ (l : List α) (b : β), Keeps (Map := Map) (l.foldlM f b) := by
  intro l
  induction l with
  | nil => intro b; exact Keeps.pure b
  | cons a l ih =>
    intro b
    rw [List.foldlM_cons]
    exact Keeps.bind (hf b a) fun b' => ih b'

/-- **`+soft-emit` keeps `cond.gen` and `drop`.**  No hypothesis on the state or on the call. -/
theorem softEmit_keeps [HoonMapKeys Map] (o : Nat) (s : SoftCall) :
    Keeps (Map := Map) (softEmit o s : CM Map Unit) := by
  unfold Comp.softEmit
  repeat (first
    | exact Keeps.softCutsM _ _ _ _ _ _ _ | exact Keeps.softConsM _ _ _ _ | exact Keeps.softFlag _ _ _ _ _ _
    | exact Keeps.softEmitMean _ _ _ _ _ _ (fun _ => Keeps.softFlag _ _ _ _ _ _)
    | exact Keeps.foldlM _ (fun _ _ => Keeps.monoTryCall _ _ _ _) _ _ | keeps_step)

/-- The fold of `+soft-done` keeps `cond.gen` and `drop`, for every model `E` of `+soft-emit` that does. -/
theorem softDoneL_keeps (E : Nat → SoftCall → CM Map Unit) (hE : ∀ o s, Keeps (E o s)) :
    ∀ l : List (Nat × SoftCall), Keeps (Map := Map) (softDoneL E l : CM Map Unit) := by
  intro l
  induction l with
  | nil => unfold Comp.softDoneL; exact Keeps.pure _
  | cons x rest ih =>
    obtain ⟨o, s⟩ := x
    unfold Comp.softDoneL
    exact Keeps.bind (hE o s) fun _ => ih

/-- **`+soft-done` keeps `cond.gen` and `drop`.** -/
theorem softDone_keeps [HoonMapKeys Map] (tapS : Map SoftCall → List (Nat × SoftCall)) {st : GenSf Map}
    {g' : Gen Map} (h : softDone softEmit tapS st = some g') : g'.cond = st.g.cond ∧ g'.drop = st.g.drop := by
  unfold Comp.softDone at h
  by_cases hd : st.g.drop = true
  · rw [if_pos hd] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [if_neg hd] at h
    cases hl : softDoneL softEmit (tapS st.soft) st.g with
    | none => rw [hl] at h; cases h
    | some p =>
      rw [hl] at h
      cases h
      exact softDoneL_keeps softEmit softEmit_keeps _ st.g p.1 p.2 hl

end Formalization.SkaModel.RunSpec
