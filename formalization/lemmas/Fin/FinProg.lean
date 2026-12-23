import lemmas.Fin.FinProgDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (PROG): the recursion, the oracle made of the compiled callees (track FIN, run six, 2026-12-20)

The knot of the per-function laws.  For a table of nomms `code` and a table of compiled code `P` (`Prog`,
`FinProgDef.lean`) that is CLOSED (every call op by subject of a code of `P` finds a code by subject in `P`), in
which every straight by arguments satisfies (FIN) by fuel (`FinAt`) and every straight by subject (FIN) at `mono`
`&` by fuel (`FinMonoAt`): the oracle that RUNS the compiled callees to the depth `d` (`progO`) answers, as the
reference does, every call that the reference runs with `m` fuel or less, when `2 * m ≤ d` (`prog_oracle`).  No
oracle is assumed.  `prog_args` and `prog_subj` are (PROG) at a bell of the table.

The measure is the fuel of the reference; the depth of the code side follows it, two depths per fuel: the code by
subject of a bell asks only calls that the reference runs with less fuel (slack 0); the code by arguments asks
such calls and, at its fall, the bell itself by subject at the fuel of the run (slack 1).

The laws are asked only of the entries that the tables have.  A law quantifies over the oracles that are right on
EVERY bell (`OracleAt`), and the program's oracle can be right only on the bells that have code; the two meet in
`hybO`: the program's oracle on the bells that have a code by subject, the reference itself on the others.  It
satisfies `OracleAt` (`hybO_at`), and a closed code does not tell it from the program's oracle (`execEntry_oracle`).

The premises that are not laws of a code: `CodeOK`; (FOL) of the table (`FolOK`); (NEED-DET) (`NeedDet`), a
statement about the reference and the need alone; and of the indirect call `nk`, that it answers as `+mink` does
below a bound `N` (the real one compiles new code: the outer induction, not this file). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The clause `trace`: a code does not read the content of mean frames -/

/-- The oracle does not read the content of mean frames (`OracleBlind` (b); the same statement as `OracleTrace`
of `RunS/RunSoftEmit.lean`). -/
def TraceBlind (O : Oracle σ) : Prop :=
  ∀ st b m vals t t' gul, t.map blurFrame = t'.map blurFrame →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)

/-- **A straight does not read the content of mean frames** where its oracle does not: the adapter of
`runSoft_blur` (`RunS/RunSoftBlur.lean`) through `execEntry_runFrom` and `runSoft_idle`. -/
theorem execEntry_trace {O : Oracle σ} (h : TraceBlind O) (st : σ) (c : Straight TM) (vals : List Noun)
    {t t' : Trace} (scry : Noun) (ht : t.map blurFrame = t'.map blurFrame) :
    sameAnswer (execEntry libT O st c vals t scry) (execEntry libT O st c vals t' scry) := by
  rw [execEntry_runFrom, execEntry_runFrom, ← runSoft_idle, ← runSoft_idle]
  have hB : OracleTrace O := h
  have hX : ∀ o, (Hook.idle : Hook σ).Blur o := fun o => Hook.Blur.inert (Hook.idle_inert o)
  have key : ∀ {t t' : Trace}, t.map blurFrame = t'.map blurFrame → ∀ r,
      runSoft O c.blocks Hook.idle [] scry st (SkaModel.regsOf vals) t (jmp0 0) = some r →
      ∃ r', runSoft O c.blocks Hook.idle [] scry st (SkaModel.regsOf vals) t' (jmp0 0) = some r' ∧
        blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2 :=
    fun ht r hr => runSoft_blur hB hX st _ _ _ r hr _ ht
  cases e1 : runSoft O c.blocks Hook.idle [] scry st (SkaModel.regsOf vals) t (jmp0 0) with
  | some r =>
    obtain ⟨r', hr', hb, hs⟩ := key ht r e1
    rw [hr']
    exact ⟨hb, congrArg some hs⟩
  | none =>
    cases e2 : runSoft O c.blocks Hook.idle [] scry st (SkaModel.regsOf vals) t' (jmp0 0) with
    | none => exact ⟨rfl, rfl⟩
    | some r' =>
      obtain ⟨r, hr, _⟩ := key ht.symm r' e2
      rw [hr] at e1
      cases e1

/-- **The oracle of the compiled program does not read the content of mean frames**, at every depth. -/
theorem progO_trace (P : Prog) (nk : Noun → Noun → Noun → Option Tone) : ∀ d, TraceBlind (progO P nk d)
  | 0 => fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩
  | d + 1 => fun st b m vals t t' gul ht => by
    rw [progO_call, progO_call]
    cases P.pick b m with
    | none => exact ⟨rfl, rfl⟩
    | some c => exact execEntry_trace (progO_trace P nk d) st c vals gul ht

/-! ## 2. Closure: the calls by subject of a code -/

/-- The bell that an op calls by subject. -/
def poleSubj : Pole → Option Bell
  | Pole.csl a _ _ => some a
  | Pole.csf a _ _ _ => some a
  | Pole.csm a _ _ _ => some a
  | _ => Option.none

/-- The bell that a terminator calls by subject. -/
def finSubj : Termin → Option Bell
  | Termin.jsp a _ => some a
  | Termin.jsf a _ _ => some a
  | _ => Option.none

/-- Every call by subject of the block is of a bell of `S`. -/
def BlobIn (S : Bell → Prop) (b : Blob) : Prop :=
  (∀ p ∈ b.body, ∀ a, poleSubj p = some a → S a) ∧ (∀ a, finSubj b.fin = some a → S a)

/-- Every call by subject of the straight is of a bell of `S`. -/
def SubjIn (S : Bell → Prop) (c : Straight TM) : Prop :=
  ∀ o b, HoonMap.get c.blocks o = some b → BlobIn S b

/-- **The program is closed**: every op that calls by subject, in every code of the program, calls a bell that has
a code by subject in the program.  (A call by arguments needs no clause: the oracle is asked about it only where
the callee has a need, and the need is that of its straight by arguments, `Prog.need`.) -/
def Prog.Closed (P : Prog) : Prop :=
  ∀ b m c, P.pick b m = some c → SubjIn (fun a => (P.mono a).isSome = true) c

/-! ## 3. A code depends on its oracle through its calls -/

section Congr

variable {O O' : Oracle σ} {S : Bell → Prop}

theorem execPole_oracle
    (hcall : ∀ st a m vals t gul, (m = true → S a) → O.call st a m vals t gul = O'.call st a m vals t gul)
    (hnok : ∀ st u f gul, O.nok st u f gul = O'.nok st u f gul)
    (scry : Noun) (p : Pole) (hp : ∀ a, poleSubj p = some a → S a) (st : σ) (regs : Regs) (tr : Trace) :
    execPole libT O scry st p regs tr = execPole libT O' scry st p regs tr := by
  have hA : ∀ st a vals t gul, O.call st a false vals t gul = O'.call st a false vals t gul :=
    fun st a vals t gul => hcall st a false vals t gul (fun h => by cases h)
  cases p with
  | nok u f d => simp only [execPole, hnok]
  | cal a v d => simp only [execPole, hA]
  | caf a v d n => simp only [execPole, hA]
  | cam a v d k => simp only [execPole, hA]
  | csl a s d =>
    have hS : ∀ st vals t gul, O.call st a true vals t gul = O'.call st a true vals t gul :=
      fun st vals t gul => hcall st a true vals t gul (fun _ => hp a rfl)
    simp only [execPole, hS]
  | csf a s d n =>
    have hS : ∀ st vals t gul, O.call st a true vals t gul = O'.call st a true vals t gul :=
      fun st vals t gul => hcall st a true vals t gul (fun _ => hp a rfl)
    simp only [execPole, hS]
  | csm a s d k =>
    have hS : ∀ st vals t gul, O.call st a true vals t gul = O'.call st a true vals t gul :=
      fun st vals t gul => hcall st a true vals t gul (fun _ => hp a rfl)
    simp only [execPole, hS]
  | _ => rfl

theorem runOps_oracle
    (hcall : ∀ st a m vals t gul, (m = true → S a) → O.call st a m vals t gul = O'.call st a m vals t gul)
    (hnok : ∀ st u f gul, O.nok st u f gul = O'.nok st u f gul) (scry : Noun) :
    ∀ (ps : List Pole), (∀ p ∈ ps, ∀ a, poleSubj p = some a → S a) → ∀ (st : σ) (regs : Regs) (tr : Trace),
      runOps O scry st regs tr ps = runOps O' scry st regs tr ps
  | [], _, _, _, _ => rfl
  | p :: rest, h, st, regs, tr => by
    simp only [runOps]
    rw [execPole_oracle hcall hnok scry p (h p (List.mem_cons_self ..))]
    cases execPole libT O' scry st p regs tr with
    | none => rfl
    | some x =>
      obtain ⟨ton, regs', tr', st'⟩ := x
      cases ton with
      | zero v => exact runOps_oracle hcall hnok scry rest (fun q hq => h q (List.mem_cons_of_mem _ hq)) st' regs' tr'
      | one v => rfl
      | two v => rfl

theorem finStep_oracle
    (hcall : ∀ st a m vals t gul, (m = true → S a) → O.call st a m vals t gul = O'.call st a m vals t gul)
    (scry : Noun) (fin : Termin) (hf : ∀ a, finSubj fin = some a → S a) (st : σ) (regs : Regs) (tr : Trace) :
    finStep O scry fin st regs tr = finStep O' scry fin st regs tr := by
  have hA : ∀ st a vals t gul, O.call st a false vals t gul = O'.call st a false vals t gul :=
    fun st a vals t gul => hcall st a false vals t gul (fun h => by cases h)
  cases fin with
  | jmp a v => simp only [finStep, hA]
  | jmf a v n => simp only [finStep, hA]
  | jsp a r =>
    have hS : ∀ st vals t gul, O.call st a true vals t gul = O'.call st a true vals t gul :=
      fun st vals t gul => hcall st a true vals t gul (fun _ => hf a rfl)
    simp only [finStep, hS]
  | jsf a r n =>
    have hS : ∀ st vals t gul, O.call st a true vals t gul = O'.call st a true vals t gul :=
      fun st vals t gul => hcall st a true vals t gul (fun _ => hf a rfl)
    simp only [finStep, hS]
  | _ => rfl

theorem blockStep_oracle
    (hcall : ∀ st a m vals t gul, (m = true → S a) → O.call st a m vals t gul = O'.call st a m vals t gul)
    (hnok : ∀ st u f gul, O.nok st u f gul = O'.nok st u f gul) (scry : Noun) (b : Blob) (hb : BlobIn S b)
    (rqs : List Req) (st : σ) (regs : Regs) (tr : Trace) (j : Jmp) :
    blockStep O scry b rqs st regs tr j = blockStep O' scry b rqs st regs tr j := by
  unfold blockStep
  cases evalPass j.args b.par regs with
  | none => rfl
  | some regs1 =>
    simp only [Option.bind_some]
    cases List.foldlM fillReq regs1 rqs with
    | none => rfl
    | some regs2 =>
      simp only
      rw [runOps_oracle hcall hnok scry b.body hb.1]
      cases runOps O' scry st regs2 tr b.body with
      | none => rfl
      | some x =>
        obtain ⟨ton, regs', tr', st'⟩ := x
        cases ton with
        | zero v => exact finStep_oracle hcall scry b.fin hb.2 st' regs' tr'
        | one v => rfl
        | two v => rfl

theorem runFrom_oracle_le
    (hcall : ∀ st a m vals t gul, (m = true → S a) → O.call st a m vals t gul = O'.call st a m vals t gul)
    (hnok : ∀ st u f gul, O.nok st u f gul = O'.nok st u f gul) (scry : Noun) (bl : TM Blob)
    (hbl : ∀ o b, HoonMap.get bl o = some b → BlobIn S b) :
    ∀ (st : σ) (regs : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runFrom O bl [] scry st regs tr j = some r → runFrom O' bl [] scry st regs tr j = some r := by
  apply runFrom_induct
  intro st regs trace j b x r hb hx hrec
  rw [runFrom_eq, hb]
  simp only [Option.bind_some]
  rw [← blockStep_oracle hcall hnok scry b (hbl _ _ hb), hx]
  simp only [Option.bind_some]
  cases x with
  | inl r' => simp only [runCont]; rw [hrec]
  | inr y => obtain ⟨st', regs', tr', j'⟩ := y; exact hrec.2

/-- **Two oracles that agree on the calls of a code run it alike**: on every call by arguments, on the calls by
subject of the bells of `S`, and on the indirect calls, for a straight whose calls by subject are of bells of
`S`. -/
theorem execEntry_oracle
    (hcall : ∀ st a m vals t gul, (m = true → S a) → O.call st a m vals t gul = O'.call st a m vals t gul)
    (hnok : ∀ st u f gul, O.nok st u f gul = O'.nok st u f gul) (c : Straight TM) (hc : SubjIn S c)
    (st : σ) (vals : List Noun) (t : Trace) (scry : Noun) :
    execEntry libT O st c vals t scry = execEntry libT O' st c vals t scry := by
  rw [execEntry_runFrom, execEntry_runFrom]
  cases h : runFrom O c.blocks [] scry st (SkaModel.regsOf vals) t (jmp0 0) with
  | some r => exact (runFrom_oracle_le hcall hnok scry c.blocks hc _ _ _ _ r h).symm
  | none =>
    cases h' : runFrom O' c.blocks [] scry st (SkaModel.regsOf vals) t (jmp0 0) with
    | none => rfl
    | some r =>
      rw [runFrom_oracle_le (O := O') (O' := O) (fun st a m vals t gul hm => (hcall st a m vals t gul hm).symm)
        (fun st u f gul => (hnok st u f gul).symm) scry c.blocks hc _ _ _ _ r h'] at h
      cases h

end Congr

/-! ## 4. The premises of the table -/

/-- **(FOL) for the table**: on every subject that fits a bell, the formula parts that the code of the bell's nomm
does not run return (`FolAt`, `Run/LawRun.lean`).  `FolAt` of a caller does not descend into the nomm of a callee,
so (FOL) of the callees is asked of the table. -/
def FolOK (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ b nm x, code b = some nm → SkaModel.Fits b.less x → FolAt (gul := gul) code nm x

/-- **(NEED-DET): the reference does not see what `+soft-cons` changes.**  On a subject `x` that fits the bell and
the subject `y` that `+soft-cons` rebuilds of it for the need of the bell (`Reb`: some leaves that the need does
not have hold the data of the bell's sock), the reference gives, at the same fuel, outcomes that are the same up
to the content of mean frames.  A statement about `nommF` and the need alone, on the pairs that the clause `soft`
of `OracleAt` asks.  It is what `OracleBlind` (a) asked of the oracle, said of the reference: the code by subject
is run on `y` where the reference ran on `x`. -/
def NeedDet (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (gul : Noun := A 0) : Prop :=
  ∀ b nm nd x y t m r, code b = some nm → need b = some nd →
    SkaModel.Fits b.less x → Reb nd b.less x y →
    nommF libT gul code m t x nm = some r →
    ∃ r', nommF libT gul code m t y nm = some r' ∧ blur (some r') = blur (some r)

/-- What (RUN) takes of a subject that fits its bell: `CodeOK` and (FOL) of the table. -/
theorem fits_of_table {code : Bell → Option Nomm} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) {b : Bell}
    {nm : Nomm} {x : Noun} (hb : code b = some nm) (hx : SkaModel.Fits b.less x) : Fits (gul := gul) code nm x :=
  ⟨⟨_, _, hc b nm hb, hx⟩, hfol b nm x hb hx⟩

/-! ## 5. The oracle on the bells that have code, and the reference on the others -/

/-- **`OracleAt` on the bells of `S`**: the clauses `subj` and `soft` are asked only of the bells that have a code
by subject. -/
structure OracleOn (O : Oracle σ) (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (S : Bell → Bool)
    (n k : Nat) (gul : Noun := A 0) : Prop where
  args : ∀ st b nm x vals t r m, m < n → code b = some nm → SkaModel.Fits b.less x →
    (need b).bind (fun nd => split nd x) = some vals → nommF libT gul code m t x nm = some r →
    sameAnswer (O.call st b false vals t gul) (some (r, st))
  subj : ∀ st b nm x t r m, m < n + k → S b = true → code b = some nm → SkaModel.Fits b.less x →
    nommF libT gul code m t x nm = some r → sameAnswer (O.call st b true [x] t gul) (some (r, st))
  soft : ∀ st b nm nd x y t r m, m < n + k → S b = true → code b = some nm → need b = some nd →
    SkaModel.Fits b.less x → Reb nd b.less x y →
    nommF libT gul code m t x nm = some r → sameAnswer (O.call st b true [y] t gul) (some (r, st))
  nok : ∀ st u f r m, m < n → minkF libT gul m [] u f = some r → O.nok st u f gul = some (r, st)
  trace : ∀ st b m vals t t' gul, t.map blurFrame = t'.map blurFrame →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)

/-- A smaller fuel, a smaller bound of the calls by subject: a weaker predicate. -/
theorem OracleOn.weaken {O : Oracle σ} {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {S : Bell → Bool}
    {n k n' k' : Nat} (h : OracleOn (gul := gul) O code need S n k) (hn : n' ≤ n) (hk : n' + k' ≤ n + k) :
    OracleOn (gul := gul) O code need S n' k' where
  args := fun st b nm x vals t r m hm => h.args st b nm x vals t r m (by omega)
  subj := fun st b nm x t r m hm => h.subj st b nm x t r m (by omega)
  soft := fun st b nm nd x y t r m hm => h.soft st b nm nd x y t r m (by omega)
  nok := fun st u f r m hm => h.nok st u f r m (by omega)
  trace := h.trace

/-- **The hybrid**: the oracle `O` on every call by arguments and on the calls by subject of the bells of `S`; on
a call by subject of another bell, the reference with the fuel `F`. -/
def hybO (code : Bell → Option Nomm) (S : Bell → Bool) (F : Nat) (O : Oracle σ) : Oracle σ :=
  ⟨fun st b m vals t gul =>
    if m = true ∧ S b = false then
      (code b).bind fun nm => match vals with
        | [y] => (nommF libT gul code F t y nm).map fun r => (r, st)
        | _ => Option.none
    else O.call st b m vals t gul, O.nok⟩

theorem hybO_call {code : Bell → Option Nomm} {S : Bell → Bool} {F : Nat} {O : Oracle σ} {b : Bell} {m : Bool}
    (hm : m = true → S b = true) (st : σ) (vals : List Noun) (t : Trace) (gul : Noun) :
    (hybO code S F O).call st b m vals t gul = O.call st b m vals t gul := by
  show (if m = true ∧ S b = false then _ else _) = _
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rw [hm h1] at h2
  cases h2

theorem sameAnswer_map {a b : Option Tone} (st : σ) (h : blur a = blur b) :
    sameAnswer (a.map fun r => (r, st)) (b.map fun r => (r, st)) := by
  have hs := blur_isSome h
  cases a with
  | none =>
    cases b with
    | none => exact ⟨rfl, rfl⟩
    | some y => cases hs
  | some x =>
    cases b with
    | none => cases hs
    | some y => exact ⟨h, rfl⟩

/-- **The hybrid satisfies `OracleAt`** where the oracle satisfies it on the bells of `S`, the reference is blind
to what `+soft-cons` changes, and the fuel of the hybrid covers the bound. -/
theorem hybO_at {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {S : Bell → Bool} {O : Oracle σ}
    {n k F : Nat} (h : OracleOn (gul := gul) O code need S n k) (hdet : NeedDet (gul := gul) code need) (hF : n + k ≤ F + 1) :
    OracleAt (gul := gul) (hybO code S F O) code need n k where
  args := fun st b nm x vals t r m hm hb hx hv hr => by
    rw [hybO_call (fun h => by cases h)]
    exact h.args st b nm x vals t r m hm hb hx hv hr
  subj := fun st b nm x t r m hm hb hx hr => by
    cases hS : S b with
    | true =>
      rw [hybO_call (fun _ => hS)]
      exact h.subj st b nm x t r m hm hS hb hx hr
    | false =>
      have e : (hybO code S F O).call st b true [x] t gul =
          (nommF libT gul code F t x nm).map fun r => (r, st) := by
        show (if true = true ∧ S b = false then _ else _) = _
        rw [if_pos ⟨rfl, hS⟩, hb]
        rfl
      rw [e, nommF_le libT gul code (by omega : m ≤ F) t x nm r hr]
      exact ⟨rfl, rfl⟩
  soft := fun st b nm nd x y t r m hm hb hn hx hxy hr => by
    cases hS : S b with
    | true =>
      rw [hybO_call (fun _ => hS)]
      exact h.soft st b nm nd x y t r m hm hS hb hn hx hxy hr
    | false =>
      obtain ⟨r', hr', hbl⟩ := hdet b nm nd x y t m r hb hn hx hxy hr
      have e : (hybO code S F O).call st b true [y] t gul =
          (nommF libT gul code F t y nm).map fun r => (r, st) := by
        show (if true = true ∧ S b = false then _ else _) = _
        rw [if_pos ⟨rfl, hS⟩, hb]
        rfl
      rw [e, nommF_le libT gul code (by omega : m ≤ F) t y nm r' hr']
      exact ⟨hbl, rfl⟩
  nok := h.nok
  trace := fun st b m vals t t' gul ht => by
    by_cases hc : m = true ∧ S b = false
    · have e : ∀ t, (hybO code S F O).call st b m vals t gul =
          (code b).bind fun nm => match vals with
            | [y] => (nommF libT gul code F t y nm).map fun r => (r, st)
            | _ => Option.none := fun t => if_pos hc
      rw [e t, e t']
      cases code b with
      | none => exact ⟨rfl, rfl⟩
      | some nm =>
        cases vals with
        | nil => exact ⟨rfl, rfl⟩
        | cons y ys =>
          cases ys with
          | nil => exact sameAnswer_map st (nommF_blur code gul F t t' y nm ht)
          | cons _ _ => exact ⟨rfl, rfl⟩
    · have e : ∀ t, (hybO code S F O).call st b m vals t gul = O.call st b m vals t gul := fun t => if_neg hc
      rw [e t, e t']
      exact h.trace st b m vals t t' gul ht

/-! ## 6. The knot -/

/-- An answer of a stateless oracle whose tone is `r` up to the content of mean frames. -/
theorem sameAnswer_unit {a : Option (Tone × Unit)} {r : Tone} (h : blur (a.map (·.1)) = blur (some r)) :
    sameAnswer a (some (r, ())) := by
  refine ⟨h, ?_⟩
  cases a with
  | none => cases r <;> simp [blur] at h
  | some p => rfl

section Knot

variable {code : Bell → Option Nomm} {P : Prog} {nk : Noun → Noun → Noun → Option Tone}

/-- The bells that have a code by subject in the program. -/
def Prog.hasMono (P : Prog) (b : Bell) : Bool := (P.mono b).isSome

/-- A closed code does not tell the hybrid from the program's oracle. -/
theorem execEntry_hyb (hcl : P.Closed) {b : Bell} {m : Bool} {c : Straight TM} (hp : P.pick b m = some c)
    (F d : Nat) (st : Unit) (vals : List Noun) (t : Trace) (scry : Noun) :
    execEntry libT (hybO code P.hasMono F (progO P nk d)) st c vals t scry =
      execEntry libT (progO P nk d) st c vals t scry :=
  execEntry_oracle (S := fun a => (P.mono a).isSome = true)
    (fun st _ _ vals t gul hm => hybO_call hm st vals t gul) (fun _ _ _ _ => rfl) c (hcl b m c hp) st vals t scry

/-- **A call by subject, one depth up**: where the oracle of depth `d` is right below the fuel `j` (no slack), the
code by subject of a bell at depth `d + 1` answers as the reference does with the fuel `j`, on the subject itself
or on the subject that `+soft-cons` rebuilds of it. -/
theorem progO_soft (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need) (hcl : P.Closed)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    {d j : Nat} (hO : OracleOn (gul := gul) (progO P nk d) code P.need P.hasMono j 0) {b : Bell} {nm : Nomm}
    {str : Straight TM} {x y : Noun} {t : Trace} {r : Tone} (hb : code b = some nm) (hs : P.mono b = some str)
    (hx : SkaModel.Fits b.less x)
    (hxy : (∃ nd, P.need b = some nd ∧ Reb nd b.less x y) ∨ x = y)
    (hr : nommF libT gul code j t x nm = some r) :
    sameAnswer ((progO P nk (d + 1)).call () b true [y] t gul) (some (r, ())) := by
  have hy' : SkaModel.Fits b.less y ∧
      ∃ r', nommF libT gul code j t y nm = some r' ∧ blur (some r') = blur (some r) := by
    cases hxy with
    | inl h => obtain ⟨nd, hn, hreb⟩ := h; exact ⟨hreb.fits hx, hdet b nm nd x y t j r hb hn hx hreb hr⟩
    | inr h => subst h; exact ⟨hx, r, hr, rfl⟩
  obtain ⟨hy, r', hr', hbl⟩ := hy'
  have hp : P.pick b true = some str := hs
  have h := (hM b nm str hb hs).2 (hybO code P.hasMono j (progO P nk d)) () t y j (hybO_at hO hdet (by omega))
    (fits_of_table hc hfol hb hy) (by rw [hr']; rfl)
  rw [execEntry_hyb hcl hp, hr', hbl] at h
  rw [progO_call, hp]
  exact sameAnswer_unit h

/-- **A call by arguments, one depth up**: where the oracle of depth `d` is right below the fuel `j` by arguments
and at `j` by subject (slack 1), the code by arguments of a bell at depth `d + 1` answers as the reference does
with the fuel `j`. -/
theorem progO_args (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need) (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    {d j : Nat} (hO : OracleOn (gul := gul) (progO P nk d) code P.need P.hasMono j 1) {b : Bell} {nm : Nomm} {x : Noun}
    {vals : List Noun} {t : Trace} {r : Tone} (hb : code b = some nm) (hx : SkaModel.Fits b.less x)
    (hv : (P.need b).bind (fun nd => split nd x) = some vals)
    (hr : nommF libT gul code j t x nm = some r) :
    sameAnswer ((progO P nk (d + 1)).call () b false vals t gul) (some (r, ())) := by
  cases hn : P.nary b with
  | none => simp [Prog.need, hn] at hv
  | some str =>
    have hv' : split str.need x = some vals := by simpa [Prog.need, hn] using hv
    have hp : P.pick b false = some str := hn
    have h := hA b nm str hb hn (hybO code P.hasMono j (progO P nk d)) () t x vals j (hybO_at hO hdet (by omega))
      (fits_of_table hc hfol hb hx) hx (by rw [hr]; rfl) hv'
    rw [execEntry_hyb hcl hp, hr] at h
    rw [progO_call, hp]
    exact sameAnswer_unit h

/-- **(PROG), the oracle of the compiled program is right.**  For a table of nomms `code` and a closed table of
compiled code `P` in which every straight by arguments satisfies (FIN) by fuel and every straight by subject
(FIN) at `mono` `&` by fuel: the oracle that runs the compiled callees to the depth `d` answers, as the reference
does, every call that the reference runs with `m` fuel or less, when `2 * m ≤ d`: by arguments, of every bell
that has a need; by subject, of every bell that has a code by subject.  No oracle is assumed. -/
theorem prog_oracle {N : Nat} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT gul m [] u f = some r → nk u f gul = some r) :
    ∀ m, m < N → ∀ d, 2 * m ≤ d → OracleOn (gul := gul) (progO P nk d) code P.need P.hasMono (m + 1) 0 := by
  have hnok : ∀ d (st : Unit) u f r m, m < N → minkF libT gul m [] u f = some r →
      (progO P nk d).nok st u f gul = some (r, st) := by
    intro d st u f r m hm hr
    rw [progO_nok, hnk u f r m hm hr]
    rfl
  intro m
  induction m with
  | zero =>
    intro hN d _
    have h0 : ∀ {t : Trace} {x : Noun} {nm : Nomm} {r : Tone} {j : Nat}, j < 1 →
        nommF libT gul code j t x nm = some r → False := by
      intro t x nm r j hj hr
      have : j = 0 := by omega
      subst this
      cases hr
    exact
      { args := fun st b nm x vals t r j hj _ _ _ hr => (h0 hj hr).elim
        subj := fun st b nm x t r j hj _ _ _ hr => (h0 (by omega) hr).elim
        soft := fun st b nm nd x y t r j hj _ _ _ _ _ hr => (h0 (by omega) hr).elim
        nok := fun st u f r j hj hr => hnok d st u f r j (by omega) hr
        trace := progO_trace P nk d }
  | succ m ih =>
    intro hN d hd
    have ih' := ih (by omega)
    -- the calls by subject with the fuel `m + 1` or less, at the depth `2 * m + 1` and on
    have hS : ∀ e, 2 * m + 1 ≤ e → ∀ (b : Bell) (nm : Nomm) (x y : Noun) (t : Trace) (r : Tone) (j : Nat),
        j < m + 2 → P.hasMono b = true → code b = some nm → SkaModel.Fits b.less x →
        ((∃ nd, P.need b = some nd ∧ Reb nd b.less x y) ∨ x = y) →
        nommF libT gul code j t x nm = some r →
        sameAnswer ((progO P nk e).call () b true [y] t gul) (some (r, ())) := by
      intro e he b nm x y t r j hj hm hb hx hxy hr
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      obtain ⟨str, hs⟩ := Option.isSome_iff_exists.1 hm
      exact progO_soft (gul := gul) hc hfol hdet hcl hM ((ih' e' (by omega)).weaken (by omega) (by omega)) hb hs hx hxy hr
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    exact
      { args := fun st b nm x vals t r j hj hb hx hv hr => by
          have hO : OracleOn (gul := gul) (progO P nk d') code P.need P.hasMono j 1 :=
            { args := fun st b nm x vals t r i hi => (ih' d' (by omega)).args st b nm x vals t r i (by omega)
              subj := fun st b nm x t r i hi hm hb hx hr =>
                hS d' (by omega) b nm x x t r i (by omega) hm hb hx (Or.inr rfl) hr
              soft := fun st b nm nd x y t r i hi hm hb hn hx hxy hr =>
                hS d' (by omega) b nm x y t r i (by omega) hm hb hx (Or.inl ⟨nd, hn, hxy⟩) hr
              nok := fun st u f r i hi hr => hnok d' st u f r i (by omega) hr
              trace := progO_trace P nk d' }
          exact progO_args (gul := gul) hc hfol hdet hcl hA hO hb hx hv hr
        subj := fun st b nm x t r j hj hm hb hx hr =>
          hS (d' + 1) (by omega) b nm x x t r j (by omega) hm hb hx (Or.inr rfl) hr
        soft := fun st b nm nd x y t r j hj hm hb hn hx hxy hr =>
          hS (d' + 1) (by omega) b nm x y t r j (by omega) hm hb hx (Or.inl ⟨nd, hn, hxy⟩) hr
        nok := fun st u f r j hj hr => hnok (d' + 1) st u f r j (by omega) hr
        trace := progO_trace P nk (d' + 1) }

/-- **(PROG) at a bell, by arguments.**  The straight by arguments of a bell of the table, entered on the split
of a subject that fits the bell, with the compiled code of the callees to the depth `d` for its calls, gives what
the reference gives with the fuel `m`, up to the content of mean frames, when `2 * m ≤ d + 1`. -/
theorem prog_args {N : Nat} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT gul m [] u f = some r → nk u f gul = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {vals : List Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.nary b = some str) (hx : SkaModel.Fits b.less x)
    (hv : split str.need x = some vals) (hr : nommF libT gul code m t x nm = some r)
    (hm : m < N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str vals t gul).map (·.1)) = blur (some r) := by
  have hO := prog_oracle (gul := gul) hc hfol hdet hcl hA hM hnk m hm (d + 1) hd
  have hp : P.pick b false = some str := hs
  have h := (hO.args () b nm x vals t r m (by omega) hb hx (by simp [Prog.need, hs, hv]) hr).1
  rw [progO_call, hp] at h
  exact h

/-- **(PROG) at a bell, by subject.**  The straight by subject of a bell of the table, entered on a subject that
fits the bell, with the compiled code of the callees to the depth `d` for its calls, gives what the reference
gives with the fuel `m`, up to the content of mean frames, when `2 * m ≤ d + 1`. -/
theorem prog_subj {N : Nat} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT gul m [] u f = some r → nk u f gul = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (hr : nommF libT gul code m t x nm = some r) (hm : m < N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str [x] t gul).map (·.1)) = blur (some r) := by
  have hO := prog_oracle (gul := gul) hc hfol hdet hcl hA hM hnk m hm (d + 1) hd
  have hp : P.pick b true = some str := hs
  have h := (hO.subj () b nm x t r m (by omega) (by simp [Prog.hasMono, hs]) hb hx hr).1
  rw [progO_call, hp] at h
  exact h

end Knot

end Formalization.SkaModel.RunSpec
