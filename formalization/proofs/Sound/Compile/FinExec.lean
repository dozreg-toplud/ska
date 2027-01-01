import proofs.Sound.Compile.FinSame

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The two interpreters

The specification runs code by two definitions: `runFrom` (`proofs/Sound/Run/Run.lean`: block code, with requests) and
`execBlob` / `execEntry` (`proofs/Model/Ska/Interp.lean`: the code table, the interpreter that `ContractFwdAt`,
`callBody`, `topBody` and hence `Sound` read).  On the same blocks and with no request they are one behaviour:

    execAt_runFrom   : (the block at `j.there`, entered by `execBlob` with the arguments of `j`) = runFrom .. j
    execEntry_runFrom : execEntry libT O st c vals trace scry = runFrom O c.blocks [] scry st (SkaModel.regsOf vals) trace (jmp0 0)

for ANY straight code `c`: nothing of a member compile is asked.  Both are least fixed points; each direction is a
fixpoint induction (`runFrom_induct`, `execBlob.partial_correctness`). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- The body of `execBlob` (`proofs/Model/Ska/Interp.lean`), `f` standing for its recursive calls. -/
def execBody (O : Oracle σ) (s : Straight TM) (scry : Noun)
    (f : σ → Regs → Trace → Blob → List (Option Nat) → Option (Tone × σ))
    (st : σ) (regs : Regs) (trace : Trace) (b : Blob) (params : List (Option Nat)) : Option (Tone × σ) :=
  if params ≠ [] ∨ b.par ≠ [] then
    (evalPass params b.par regs) >>= fun regs' =>
      f st regs' trace { b with par := [] } []
  else
  match b.body with
  | p :: rest =>
      (execPole libT O scry st p regs trace) >>= fun (ton, regs', trace', st') =>
        match ton with
        | Tone.zero _ => (takeParts (O.rets st') p regs' rest) >>= fun y =>
            f st' y.1 trace' { b with body := y.2 } []
        | _ => some (ton, st')
  | [] =>
    match b.fin with
    | Termin.lti n r z o => (read r regs) >>= fun v =>
        let j := if (match v with | Noun.atom a => decide (a < n) | _ => false) then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => f st regs trace b' j.args
    | Termin.clq r z o => (read r regs) >>= fun v =>
        let j := match v with | Noun.cell _ _ => z | Noun.atom _ => o
        (HoonMap.get s.blocks j.there) >>= fun b' => f st regs trace b' j.args
    | Termin.eqq l r z o => (read l regs) >>= fun x => (read r regs) >>= fun y =>
        let j := if x = y then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => f st regs trace b' j.args
    | Termin.brn r z o => (read r regs) >>= fun v =>
        if v = A 0 then
          (HoonMap.get s.blocks z.there) >>= fun b' => f st regs trace b' z.args
        else if v = A 1 then
          (HoonMap.get s.blocks o.there) >>= fun b' => f st regs trace b' o.args
        else some (Tone.two trace, st)
    | Termin.brz r z o => (read r regs) >>= fun v =>
        let j := if v = A 0 then z else o
        (HoonMap.get s.blocks j.there) >>= fun b' => f st regs trace b' j.args
    | Termin.hop t =>
        (HoonMap.get s.blocks t.there) >>= fun b' => f st regs trace b' t.args
    | Termin.jmp a v => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
    | Termin.jmf a v _ => (v.mapM (read · regs)) >>= fun vs => O.call st a false vs trace scry
    | Termin.jsp a r => (read r regs) >>= fun v => O.call st a true [v] trace scry
    | Termin.jsf a r _ => (read r regs) >>= fun v => O.call st a true [v] trace scry
    | Termin.don r => (read r regs) >>= fun v => some (Tone.zero v, st)
    | Termin.dox v n => (v.mapM (read · regs)) >>= fun vs => (n.box vs) >>= fun w => some (Tone.zero w, st)
    | Termin.bom _ => some (Tone.two trace, st)

theorem execBlob_unfold (O : Oracle σ) (s : Straight TM) (scry : Noun) (st : σ) (regs : Regs) (trace : Trace)
    (b : Blob) (params : List (Option Nat)) :
    execBlob libT O s scry st regs trace b params =
      execBody O s scry (execBlob libT O s scry) st regs trace b params :=
  execBlob.eq_1 libT O s scry st regs trace b params

/-- After a block of the code table: the outcome, or `f` on the block of the next jump with its arguments. -/
def execCont (s : Straight TM) (f : σ → Regs → Trace → Blob → List (Option Nat) → Option (Tone × σ)) :
    BOut σ → Option (Tone × σ)
  | .inl r => some r
  | .inr (st, regs, tr, j) => (HoonMap.get s.blocks j.there).bind fun b' => f st regs tr b' j.args

section body
variable (O : Oracle σ) (s : Straight TM) (scry : Noun)
  (f : σ → Regs → Trace → Blob → List (Option Nat) → Option (Tone × σ))

theorem execBody_par (st : σ) (regs : Regs) (tr : Trace) (b : Blob) (params : List (Option Nat))
    (h : params ≠ [] ∨ b.par ≠ []) :
    execBody O s scry f st regs tr b params =
      (evalPass params b.par regs).bind fun regs' => f st regs' tr ⟨[], b.body, b.fin⟩ [] := by
  unfold execBody
  rw [ite_eq_left h]
  rfl

theorem execBody_cons (st : σ) (regs : Regs) (tr : Trace) (p : Pole) (rest : List Pole) (fin : Termin) :
    execBody O s scry f st regs tr ⟨[], p :: rest, fin⟩ [] =
      (execPole libT O scry st p regs tr).bind fun x =>
        match x.1 with
        | Tone.zero _ => (takeParts (O.rets x.2.2.2) p x.2.1 rest).bind fun y =>
            f x.2.2.2 y.1 x.2.2.1 ⟨[], y.2, fin⟩ []
        | _ => some (x.1, x.2.2.2) := by
  unfold execBody
  rw [ite_eq_right (by simp)]
  show (execPole libT O scry st p regs tr).bind _ = _
  cases execPole libT O scry st p regs tr with
  | none => rfl
  | some x =>
    obtain ⟨t, a, tr1, st1⟩ := x
    cases t <;> rfl

theorem execBody_nil (st : σ) (regs : Regs) (tr : Trace) (fin : Termin) :
    execBody O s scry f st regs tr ⟨[], [], fin⟩ [] = (finStep O scry fin st regs tr).bind (execCont s f) := by
  unfold execBody
  rw [ite_eq_right (by simp)]
  cases fin with
  | lti n r z o =>
    show (read r regs).bind _ = ((read r regs).bind _).bind _
    cases read r regs <;> rfl
  | clq r z o =>
    show (read r regs).bind _ = ((read r regs).bind _).bind _
    cases read r regs <;> rfl
  | eqq l r z o =>
    show (read l regs).bind _ = ((read l regs).bind _).bind _
    cases read l regs with
    | none => rfl
    | some x =>
      show (read r regs).bind _ = ((read r regs).bind _).bind _
      cases read r regs <;> rfl
  | brn r z o =>
    show (read r regs).bind _ = ((read r regs).bind _).bind _
    cases read r regs with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      by_cases h0 : v = A 0
      · rw [ite_eq_left h0, ite_eq_left h0]; rfl
      · rw [ite_eq_right h0, ite_eq_right h0]
        by_cases h1 : v = A 1
        · rw [ite_eq_left h1, ite_eq_left h1]; rfl
        · rw [ite_eq_right h1, ite_eq_right h1]; rfl
  | brz r z o =>
    show (read r regs).bind _ = ((read r regs).bind _).bind _
    cases read r regs <;> rfl
  | hop t => rfl
  | jmp a v =>
    show (v.mapM (read · regs)).bind _ = ((v.mapM (read · regs)).bind _).bind _
    cases v.mapM (read · regs) with
    | none => rfl
    | some vs => simp only [Option.bind_some]; cases O.call st a false vs tr scry <;> rfl
  | jmf a v n =>
    show (v.mapM (read · regs)).bind _ = ((v.mapM (read · regs)).bind _).bind _
    cases v.mapM (read · regs) with
    | none => rfl
    | some vs => simp only [Option.bind_some]; cases O.call st a false vs tr scry <;> rfl
  | jsp a r =>
    show (read r regs).bind _ = ((read r regs).bind _).bind _
    cases read r regs with
    | none => rfl
    | some v => simp only [Option.bind_some]; cases O.call st a true [v] tr scry <;> rfl
  | jsf a r n =>
    show (read r regs).bind _ = ((read r regs).bind _).bind _
    cases read r regs with
    | none => rfl
    | some v => simp only [Option.bind_some]; cases O.call st a true [v] tr scry <;> rfl
  | don r =>
    show (read r regs).bind _ = ((read r regs).bind _).bind _
    cases read r regs <;> rfl
  | dox v n =>
    show (v.mapM (read · regs)).bind _ = ((v.mapM (read · regs)).bind _).bind _
    cases v.mapM (read · regs) with
    | none => rfl
    | some vs => simp only [Option.bind_some]; cases n.box vs <;> rfl
  | bom x => rfl

end body

/-! ## `execBlob`, one block at a time -/

theorem execBlob_rest_le (O : Oracle σ) (s : Straight TM) (scry : Noun) :
    ∀ (n : Nat) (body : List Pole), body.length ≤ n → ∀ (fin : Termin) (st : σ) (regs : Regs) (tr : Trace),
      execBlob libT O s scry st regs tr ⟨[], body, fin⟩ [] =
        (blockRest O scry ⟨[], body, fin⟩ [] st tr regs).bind (execCont s (execBlob libT O s scry))
  | _, [], _, fin, st, regs, tr => by
    rw [execBlob_unfold, execBody_nil]
    show _ = ((runOps O scry st regs tr []).bind _).bind _
    rw [runOps_nil]
    rfl
  | 0, p :: rest, hn, _, _, _, _ => by simp at hn
  | n + 1, p :: rest, hn, fin, st, regs, tr => by
    rw [execBlob_unfold, execBody_cons]
    show _ = ((runOps O scry st regs tr (p :: rest)).bind _).bind _
    rw [runOps_cons]
    cases e : execPole libT O scry st p regs tr with
    | none => rfl
    | some x =>
      obtain ⟨t, a, tr1, st1⟩ := x
      simp only [Option.bind_some]
      cases t with
      | zero v =>
        simp only
        cases hy : takeParts (O.rets st1) p a rest with
        | none => rfl
        | some y =>
          simp only [Option.bind_some]
          exact execBlob_rest_le O s scry n y.2
            (Nat.le_trans (takeParts_length hy) (Nat.le_of_succ_le_succ hn)) fin st1 y.1 tr1
      | one _ => rfl
      | two _ => rfl

/-- A block without parameters, entered without arguments: its body and its terminator, then the next block. -/
theorem execBlob_rest (O : Oracle σ) (s : Straight TM) (scry : Noun) (body : List Pole) (fin : Termin) (st : σ)
    (regs : Regs) (tr : Trace) :
    execBlob libT O s scry st regs tr ⟨[], body, fin⟩ [] =
      (blockRest O scry ⟨[], body, fin⟩ [] st tr regs).bind (execCont s (execBlob libT O s scry)) :=
  execBlob_rest_le O s scry body.length body (Nat.le_refl _) fin st regs tr

/-- **`execBlob`, one block at a time**: the block as `blockStep` runs it (no request), then the next block. -/
theorem execBlob_block (O : Oracle σ) (s : Straight TM) (scry : Noun) (st : σ) (regs : Regs) (tr : Trace) (b : Blob)
    (params : List (Option Nat)) (k : Nat) :
    execBlob libT O s scry st regs tr b params =
      (blockStep O scry b [] st regs tr ⟨params, k⟩).bind (execCont s (execBlob libT O s scry)) := by
  rw [blockStep_rest]
  by_cases hc : params ≠ [] ∨ b.par ≠ []
  · rw [execBlob_unfold, execBody_par O s scry _ st regs tr b params hc]
    show _ = ((evalPass params b.par regs).bind _).bind _
    cases evalPass params b.par regs with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      exact execBlob_rest O s scry b.body b.fin st a tr
  · have h1 : params = [] := Classical.byContradiction fun h => hc (Or.inl h)
    have h2 : b.par = [] := Classical.byContradiction fun h => hc (Or.inr h)
    obtain ⟨par, body, fin⟩ := b
    subst h1
    cases h2
    show _ = ((evalPass [] [] regs).bind _).bind _
    have he : evalPass [] [] regs = some regs := by simp [evalPass, evalPassLoop]
    rw [he]
    exact execBlob_rest O s scry body fin st regs tr

/-- The code table entered at a jump: the block at its label, by `execBlob`, with its arguments. -/
def execAt (O : Oracle σ) (s : Straight TM) (scry : Noun) (st : σ) (regs : Regs) (tr : Trace) (j : Jmp) :
    Option (Tone × σ) :=
  (HoonMap.get s.blocks j.there).bind fun b => execBlob libT O s scry st regs tr b j.args

theorem execAt_eq (O : Oracle σ) (s : Straight TM) (scry : Noun) (st : σ) (regs : Regs) (tr : Trace) (j : Jmp) :
    execAt O s scry st regs tr j =
      (HoonMap.get s.blocks j.there).bind fun b =>
        (blockStep O scry b [] st regs tr j).bind (runCont (execAt O s scry)) := by
  unfold execAt
  cases HoonMap.get s.blocks j.there with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    rw [execBlob_block O s scry st regs tr b j.args j.there]
    cases blockStep O scry b [] st regs tr j with
    | none => rfl
    | some x =>
      cases x with
      | inl r => rfl
      | inr y => obtain ⟨st', regs', tr', j'⟩ := y; rfl

/-! ## The two directions -/

theorem run_exec_le (O : Oracle σ) (s : Straight TM) (scry : Noun) :
    ∀ (st : σ) (regs : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runFrom O s.blocks [] scry st regs tr j = some r → execAt O s scry st regs tr j = some r := by
  apply runFrom_induct
  intro st regs tr j b x r hb hx hrec
  rw [List.filter_nil] at hx
  rw [execAt_eq, hb]
  simp only [Option.bind_some]
  rw [hx]
  simp only [Option.bind_some]
  cases x with
  | inl r' => exact congrArg some hrec
  | inr y => obtain ⟨st', regs', tr', j'⟩ := y; exact hrec.2

theorem exec_run_le (O : Oracle σ) (s : Straight TM) (scry : Noun) :
    ∀ (st : σ) (regs : Regs) (tr : Trace) (b : Blob) (params : List (Option Nat)) (r : Tone × σ),
      execBlob libT O s scry st regs tr b params = some r →
      (blockStep O scry b [] st regs tr ⟨params, 0⟩).bind (runCont (runFrom O s.blocks [] scry)) = some r := by
  apply execBlob.partial_correctness libT O s scry
  intro f ih st regs tr b params r h
  have h' : execBody O s scry f st regs tr b params = some r := h
  by_cases hc : params ≠ [] ∨ b.par ≠ []
  · rw [execBody_par O s scry f st regs tr b params hc] at h'
    rw [blockStep_rest]
    show ((evalPass params b.par regs).bind _).bind _ = some r
    cases e : evalPass params b.par regs with
    | none => rw [e] at h'; cases h'
    | some a =>
      rw [e] at h'
      simp only [Option.bind_some] at h' ⊢
      have key := ih _ _ _ _ _ _ h'
      rw [blockStep_nopar _ _ _ rfl] at key
      exact key
  · have h1 : params = [] := Classical.byContradiction fun h => hc (Or.inl h)
    have h2 : b.par = [] := Classical.byContradiction fun h => hc (Or.inr h)
    obtain ⟨par, body, fin⟩ := b
    subst h1
    cases h2
    rw [blockStep_nopar _ _ _ rfl]
    cases body with
    | nil =>
      rw [execBody_nil] at h'
      rw [blockRest_nil]
      cases e : finStep O scry fin st regs tr with
      | none => rw [e] at h'; cases h'
      | some x =>
        rw [e] at h'
        simp only [Option.bind_some] at h' ⊢
        cases x with
        | inl r' => exact h'
        | inr y =>
          obtain ⟨st', regs', tr', j'⟩ := y
          have h'' : (HoonMap.get s.blocks j'.there).bind (fun b' => f st' regs' tr' b' j'.args) = some r := h'
          show runFrom O s.blocks [] scry st' regs' tr' j' = some r
          cases eb : HoonMap.get s.blocks j'.there with
          | none => rw [eb] at h''; cases h''
          | some b' =>
            rw [eb] at h''
            have key := ih _ _ _ _ _ _ h''
            rw [runFrom_eq, eb]
            simp only [Option.bind_some, List.filter_nil]
            exact key
    | cons p rest =>
      rw [execBody_cons] at h'
      show ((runOps O scry st regs tr (p :: rest)).bind _).bind _ = some r
      rw [runOps_cons]
      cases e : execPole libT O scry st p regs tr with
      | none => rw [e] at h'; cases h'
      | some x =>
        obtain ⟨t, a, tr1, st1⟩ := x
        rw [e] at h'
        simp only [Option.bind_some] at h' ⊢
        cases t with
        | zero v =>
          simp only at h' ⊢
          cases hy : takeParts (O.rets st1) p a rest with
          | none => rw [hy] at h'; cases h'
          | some y =>
            rw [hy] at h'
            simp only [Option.bind_some] at h' ⊢
            have key := ih _ _ _ _ _ _ h'
            rw [blockStep_nopar _ _ _ rfl] at key
            exact key
        | one _ => exact h'
        | two _ => exact h'

/-- **The two interpreters are one behaviour**: the code table entered at a jump by `execBlob` is `runFrom` of its
blocks, with no request, from that jump. -/
theorem execAt_runFrom (O : Oracle σ) (s : Straight TM) (scry : Noun) (st : σ) (regs : Regs) (tr : Trace) (j : Jmp) :
    execAt O s scry st regs tr j = runFrom O s.blocks [] scry st regs tr j := by
  cases e1 : runFrom O s.blocks [] scry st regs tr j with
  | some r => exact run_exec_le O s scry st regs tr j r e1
  | none =>
    cases e2 : execAt O s scry st regs tr j with
    | none => rfl
    | some r =>
      exfalso
      unfold execAt at e2
      cases eb : HoonMap.get s.blocks j.there with
      | none => rw [eb] at e2; cases e2
      | some b =>
        rw [eb] at e2
        have key := exec_run_le O s scry st regs tr b j.args r e2
        rw [runFrom_eq, eb] at e1
        simp only [Option.bind_some, List.filter_nil] at e1
        have key' : (blockStep O scry b [] st regs tr j).bind (runCont (runFrom O s.blocks [] scry)) = some r := key
        rw [e1] at key'
        cases key'

/-- **`execEntry` is `runFrom` from block 0** on the store of the argument values, for any straight code. -/
theorem execEntry_runFrom (O : Oracle σ) (st : σ) (c : Straight TM) (vals : List Noun) (tr : Trace) (scry : Noun) :
    execEntry libT O st c vals tr scry = runFrom O c.blocks [] scry st (SkaModel.regsOf vals) tr (jmp0 0) :=
  execAt_runFrom O c scry st (SkaModel.regsOf vals) tr (jmp0 0)

end Formalization.SkaModel.RunSpec
