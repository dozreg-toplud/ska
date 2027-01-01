import proofs.Sound.Compile.FinProgTop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD): a code that returns under an oracle returns the same under a larger one

The interpreter model (`execEntry`, `runFrom`) asks its oracle a call at a time.  A run that RETURNS has asked
finitely many calls and each was answered; so an oracle that answers every call that `O` answers, with the same
answer, gives the same run.  This is the order `O ⊑ O'` of the backward direction (`OracleLe`).

* `execEntry_mono`: `OracleLe O O'` and `execEntry libT O .. = some r` give `execEntry libT O' .. = some r`.

Nothing here speaks of the reference. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- **The order of the backward direction**: `O'` answers every call that `O` answers, with the same answer, and
the two read the same shapes of a state (`rets`: what `+eval-blob` takes a product apart by). -/
structure OracleLe (O O' : Oracle σ) : Prop where
  call : ∀ st a m vals t gul r, O.call st a m vals t gul = some r → O'.call st a m vals t gul = some r
  nok : ∀ st u f gul r, O.nok st u f gul = some r → O'.nok st u f gul = some r
  rets : ∀ st, O'.rets st = O.rets st

/-- **The oracle reads the shapes of the table `rts`**: at every state, an entry of `rts` is the shape the oracle
has for the bell.  The oracles of the backward direction read one table at every state (`escO`), and the hybrid, the
totalization and the cut of an oracle keep its reader; so each of them keeps this, and it gives what the laws of
`proofs/Sound/Run` ask of the shapes behind a call (`OracleRetsAt`). -/
def OracleRetsLe (O : Oracle σ) (rts : Bell → Option Rets) : Prop :=
  ∀ st b ret, rts b = some ret → O.rets st b = some ret

theorem OracleRetsLe.at {O : Oracle σ} {rts : Bell → Option Rets} (h : OracleRetsLe O rts) (gul : Noun) :
    OracleRetsAt O gul rts :=
  fun _ b _ _ _ st' ret _ hr => h st' b ret hr

/-- At a table that has fewer shapes, less is asked. -/
theorem OracleRetsLe.mono {O : Oracle σ} {rts rts' : Bell → Option Rets} (h : OracleRetsLe O rts)
    (hle : ∀ b r, rts' b = some r → rts b = some r) : OracleRetsLe O rts' :=
  fun st b ret hr => h st b ret (hle b ret hr)

/-- An oracle with the same reader reads the same table. -/
theorem OracleRetsLe.of_rets {O O' : Oracle σ} {rts : Bell → Option Rets} (h : OracleRetsLe O rts)
    (hr : ∀ st, O'.rets st = O.rets st) : OracleRetsLe O' rts :=
  fun st b ret hb => by rw [hr st]; exact h st b ret hb

theorem bind_le {α β : Type} {o o' : Option α} {k : α → Option β} {x : β} (ho : ∀ r, o = some r → o' = some r)
    (h : o.bind k = some x) : o'.bind k = some x := by
  cases o with
  | none => cases h
  | some r => rw [ho r rfl]; exact h

theorem bind_k {α β : Type} {o : Option α} {k k' : α → Option β} {x : β} (hk : ∀ r, k r = some x → k' r = some x)
    (h : o.bind k = some x) : o.bind k' = some x := by
  cases o with
  | none => cases h
  | some r => exact hk r h

section Mono

variable {O O' : Oracle σ}

theorem execPole_mono (hle : OracleLe O O') (scry : Noun) (p : Pole) (st : σ) (regs : Regs) (tr : Trace)
    (x : Tone × Regs × Trace × σ) (h : execPole libT O scry st p regs tr = some x) :
    execPole libT O' scry st p regs tr = some x := by
  cases p with
  | nok u f d =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vu => bind_k (fun vf => bind_le (hle.nok st vu vf scry))) h
  | cal a v d =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a false vs tr scry)) h
  | caf a v d n =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a false vs tr scry)) h
  | cam a v d k =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a false vs tr scry)) h
  | csl a s d =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a true [vs] tr scry)) h
  | csf a s d n =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a true [vs] tr scry)) h
  | csm a s d k =>
    simp only [execPole] at h ⊢
    exact bind_k (fun vs => bind_le (hle.call st a true [vs] tr scry)) h
  | _ => exact h

theorem runOps_mono_le (hle : OracleLe O O') (scry : Noun) :
    ∀ (n : Nat) (ps : List Pole), ps.length ≤ n → ∀ (st : σ) (regs : Regs) (tr : Trace)
      (x : Tone × Regs × Trace × σ),
      runOps O scry st regs tr ps = some x → runOps O' scry st regs tr ps = some x
  | _, [], _, st, regs, tr, x, h => by rw [runOps_nil] at h ⊢; exact h
  | 0, p :: rest, hn, _, _, _, _, _ => absurd hn (by simp)
  | n + 1, p :: rest, hn, st, regs, tr, x, h => by
    rw [runOps_cons] at h ⊢
    cases hp : execPole libT O scry st p regs tr with
    | none => rw [hp] at h; cases h
    | some y =>
      rw [hp] at h
      rw [execPole_mono hle scry p st regs tr y hp]
      obtain ⟨ton, regs', tr', st'⟩ := y
      cases ton with
      | zero v =>
        simp only [Option.bind_some] at h ⊢
        rw [hle.rets st']
        cases htp : takeParts (O.rets st') p regs' rest with
        | none => rw [htp] at h; cases h
        | some z =>
          rw [htp] at h
          simp only [Option.bind_some] at h ⊢
          exact runOps_mono_le hle scry n z.2
            (Nat.le_trans (takeParts_length htp) (Nat.le_of_succ_le_succ hn)) st' z.1 tr' x h
      | one v => exact h
      | two v => exact h

theorem runOps_mono (hle : OracleLe O O') (scry : Noun) (ps : List Pole) (st : σ) (regs : Regs) (tr : Trace)
    (x : Tone × Regs × Trace × σ) (h : runOps O scry st regs tr ps = some x) :
    runOps O' scry st regs tr ps = some x :=
  runOps_mono_le hle scry ps.length ps (Nat.le_refl _) st regs tr x h

theorem finStep_mono (hle : OracleLe O O') (scry : Noun) (fin : Termin) (st : σ) (regs : Regs) (tr : Trace)
    (x : BOut σ) (h : finStep O scry fin st regs tr = some x) : finStep O' scry fin st regs tr = some x := by
  cases fin with
  | jmp a v =>
    simp only [finStep] at h ⊢
    exact bind_k (fun vs hv => by
      cases hc : O.call st a false vs tr scry with
      | none => rw [hc] at hv; cases hv
      | some r => rw [hc] at hv; rw [hle.call st a false vs tr scry r hc]; exact hv) h
  | jmf a v n =>
    simp only [finStep] at h ⊢
    exact bind_k (fun vs hv => by
      cases hc : O.call st a false vs tr scry with
      | none => rw [hc] at hv; cases hv
      | some r => rw [hc] at hv; rw [hle.call st a false vs tr scry r hc]; exact hv) h
  | jsp a r =>
    simp only [finStep] at h ⊢
    exact bind_k (fun vs hv => by
      cases hc : O.call st a true [vs] tr scry with
      | none => rw [hc] at hv; cases hv
      | some r => rw [hc] at hv; rw [hle.call st a true [vs] tr scry r hc]; exact hv) h
  | jsf a r n =>
    simp only [finStep] at h ⊢
    exact bind_k (fun vs hv => by
      cases hc : O.call st a true [vs] tr scry with
      | none => rw [hc] at hv; cases hv
      | some r => rw [hc] at hv; rw [hle.call st a true [vs] tr scry r hc]; exact hv) h
  | _ => exact h

theorem blockStep_mono (hle : OracleLe O O') (scry : Noun) (b : Blob) (rqs : List Req) (st : σ) (regs : Regs)
    (tr : Trace) (j : Jmp) (x : BOut σ) (h : blockStep O scry b rqs st regs tr j = some x) :
    blockStep O' scry b rqs st regs tr j = some x := by
  unfold blockStep at h ⊢
  cases hp : evalPass j.args b.par regs with
  | none => simp only [hp] at h; cases h
  | some regs1 =>
    simp only [hp, Option.bind_some] at h ⊢
    cases hq : List.foldlM fillReq regs1 rqs with
    | none => simp only [hq] at h ⊢; exact h
    | some regs2 =>
      simp only [hq] at h ⊢
      cases ho : runOps O scry st regs2 tr b.body with
      | none => simp only [ho] at h; cases h
      | some y =>
        simp only [ho, Option.bind_some] at h
        rw [runOps_mono hle scry b.body st regs2 tr y ho]
        simp only [Option.bind_some]
        obtain ⟨ton, regs', tr', st'⟩ := y
        cases ton with
        | zero v => exact finStep_mono hle scry b.fin st' regs' tr' x h
        | one v => exact h
        | two v => exact h

/-- **A run that returns under an oracle returns the same under a larger one.** -/
theorem runFrom_mono (hle : OracleLe O O') (scry : Noun) (bl : TM Blob) (rq : List Req) :
    ∀ (st : σ) (regs : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runFrom O bl rq scry st regs tr j = some r → runFrom O' bl rq scry st regs tr j = some r := by
  apply runFrom_induct
  intro st regs trace j b x r hb hx hrec
  rw [runFrom_eq, hb]
  simp only [Option.bind_some]
  rw [blockStep_mono hle scry b _ st regs trace j x hx]
  simp only [Option.bind_some]
  cases x with
  | inl r' => simp only [runCont]; rw [hrec]
  | inr y => obtain ⟨st', regs', tr', j'⟩ := y; exact hrec.2

/-- **A straight that returns under an oracle returns the same under a larger one.** -/
theorem execEntry_mono (hle : OracleLe O O') (c : Straight TM) (st : σ) (vals : List Noun) (t : Trace)
    (scry : Noun) (r : Tone × σ) (h : execEntry libT O st c vals t scry = some r) :
    execEntry libT O' st c vals t scry = some r := by
  rw [execEntry_runFrom] at h ⊢
  exact runFrom_mono hle scry c.blocks [] _ _ _ _ r h

end Mono

end Formalization.SkaModel.RunSpec
