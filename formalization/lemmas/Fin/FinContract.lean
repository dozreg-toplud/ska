import lemmas.Fin.FinProgTop
import lemmas.Ska.Statements

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The contract at the indirect call: the induction of the assembly (track FIN, run sixteen, task 3)

(PROG) (`FinProg.lean`, `FinProgTop.lean`) is about ONE closed table of compiled code `P` and the oracle
`progO P nk d` that runs the compiled callees and answers the indirect call by a parameter `nk`.  The interpreter
(`interp lib poke k`, `lemmas/Ska/Interp.lean`) answers the indirect call by a `%full` poke, which GROWS the
table, and then runs the new code.  This file says how the two meet.

1. **`nk` is the reference itself.**  `nkBelow N` (the reference below the fuel `N`) and `nkRef` (the reference)
   are instances of `nk`: `hnk` of (PROG) holds of `nkBelow N` at `N` and of `nkRef` at every bound
   (`nkBelow_fwd`, `nkRef_fwd`), and the converse clause `nkB` of the backward track holds of both
   (`nkBelow_bwd`, `nkRef_bwd`).  So `progO P nkRef d` is a HYBRID machine: compiled code at the direct calls, the
   reference at the indirect ones; it has no state and its table does not grow.  (PROG) and its converse are laws
   of the hybrid against the reference; no instance of `nk` from the interpreter is needed.

2. **(PROG) with the bound of the indirect call strictly below the fuel of the run**: `prog_subj_le`,
   `prog_args_le`, `prog_top_subj_le`, `prog_top_args_le`.  `prog_top_*` take `hnk` below `N` for a run of fuel
   `m < N`: the bound of the indirect calls is that of the run itself, and an induction on the fuel cannot give
   it.  The recursion `prog_oracle` has the strict form inside (a call of fuel `j` is given an oracle of bound
   `j`); the `_le` forms state it: a run of fuel `m ≤ N` with `hnk` below `N`.

3. **The induction of the assembly**, both halves, as statements that build:
   * forward, `NokFwd poke Inv Ext N`: at every state of the invariant, where the reference returns on `[u f]`
     with a fuel below `N`, `+eval-top` returns the same up to the content of mean frames, in a state of the
     invariant that extends the state.  **The measure is the fuel of the reference** (`nokFwd_all`, from
     `nokFwd_succ`).
   * backward, `NokBwd poke Inv Ext k`: what the interpreter of depth `k` returns at an indirect call, the
     reference returns.  **The measure is the depth of the interpreter** (`nokBwd_all`, from `nokBwd_succ`).
   * One number carries both (`nok_both`), but the halves do not use each other: the forward step uses the
     forward half below, the backward step the backward half below.

   The steps take three hypotheses each, by owner:
   * `FullF` (totality track): a `%full` poke at a formula that is a cell and not under `%bare` returns an `%ir`
     with one argument, the need `this`, a block 0 with no parameter (what `topBody` asks before it runs it);
   * `ProgF` / `ProgB` ((PROG) and its converse at the poke): the hybrid of the table `PG st1` of the state
     behind the poke, run on the code of the poke, against the reference on `[u f]`.  `FullMono` says where the
     code of the poke stands in the table (the entry by subject of a bell that the subject fits, whose formula is
     the ovum's).  From it `progRef_of_mono` gives (PROG) at the poke over the hybrid of `nkRef`.  **`ProgF` does
     NOT follow from the present (PROG)**: it bounds the indirect calls by the fuel of the reference by FORMULA
     (the measure of the induction), and (PROG) bounds them by the fuel of the reference by NOMM, which is larger
     at every `%9` (`code_agree`).  What it takes is that the indirect calls met in the run of the nomm return
     below the fuel of `+mink` on `[u f]`: the forward agreement of the nomm with `+mink` over call ANSWERS
     capped below that fuel, which is `nommA_fwd_cap` (`FinNommCap.lean`), and (PROG) over such answers, which
     waits for the law (RUN) over answers;
   * `SimF` / `SimB` (the simulation of the hybrid by the interpreter and back, at the code of the poke): the one
     place where the table GROWS.  What it needs of the state (not proved here, see the report, section 76): the
     table `PG` and the code table are monotone along `Ext` at the bells a code of the table calls, a `%dire`
     poke at such a bell answers with the straight of `PG` at every later state (for `nary.cache`, whose entries
     the driver's cut takes out, `PG` is the totality track's ghost table and this is the congruence of the
     compile), and `execEntry` is monotone in the answers of its oracle up to the content of mean frames.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

/-! ## 1. The reference at the indirect call -/

open Classical in
/-- **The reference below a fuel**, as an answer of the indirect call. -/
noncomputable def nkBelow (N : Nat) (u f gul : Noun) : Option Tone :=
  if h : ∃ r m, m < N ∧ minkF libT gul m [] u f = some r then some (Classical.choose h) else Option.none

theorem nkBelow_fwd {N m : Nat} {u f gul : Noun} {r : Tone} (hm : m < N)
    (h : minkF libT gul m [] u f = some r) : nkBelow N u f gul = some r := by
  have hex : ∃ r m, m < N ∧ minkF libT gul m [] u f = some r := ⟨r, m, hm, h⟩
  unfold nkBelow
  rw [dif_pos hex]
  obtain ⟨m', -, h'⟩ := Classical.choose_spec hex
  exact congrArg some (minkF_det libT gul h' h)

theorem nkBelow_bwd {N : Nat} {u f gul : Noun} {r : Tone} (h : nkBelow N u f gul = some r) :
    ∃ m, m < N ∧ minkF libT gul m [] u f = some r := by
  unfold nkBelow at h
  split at h
  · rename_i hex
    cases h
    exact Classical.choose_spec hex
  · cases h

open Classical in
/-- **The reference**, as an answer of the indirect call. -/
noncomputable def nkRef (u f gul : Noun) : Option Tone :=
  if h : ∃ r m, minkF libT gul m [] u f = some r then some (Classical.choose h) else Option.none

/-- `hnk` of (PROG) at every bound, `nkF` of the backward track. -/
theorem nkRef_fwd {m : Nat} {u f gul : Noun} {r : Tone} (h : minkF libT gul m [] u f = some r) :
    nkRef u f gul = some r := by
  have hex : ∃ r m, minkF libT gul m [] u f = some r := ⟨r, m, h⟩
  unfold nkRef
  rw [dif_pos hex]
  obtain ⟨m', h'⟩ := Classical.choose_spec hex
  exact congrArg some (minkF_det libT gul h' h)

/-- `nkB` of the backward track. -/
theorem nkRef_bwd {u f gul : Noun} {r : Tone} (h : nkRef u f gul = some r) :
    ∃ m, minkF libT gul m [] u f = some r := by
  unfold nkRef at h
  split at h
  · rename_i hex
    cases h
    exact Classical.choose_spec hex
  · cases h

/-! ## 2. (PROG) with the indirect calls strictly below the fuel of the run -/

section Le

variable {code : Bell → Option Nomm} {P : Prog} {nk : Noun → Noun → Noun → Option Tone}

/-- **(PROG) by subject, the indirect calls below the fuel of the run.** -/
theorem prog_subj_le {N : Nat} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT gul m [] u f = some r → nk u f gul = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (hr : nommF libT gul code m t x nm = some r) (hm : m ≤ N) (hd : 2 * m ≤ d + 2) :
    blur ((execEntry libT (progO P nk d) () str [x] t gul).map (·.1)) = blur (some r) := by
  cases m with
  | zero => cases hr
  | succ j =>
    have hO := prog_oracle (gul := gul) hc hfol hdet hcl hA hM hnk j (by omega) d (by omega)
    have h := (progO_soft (gul := gul) hc hfol hdet hcl hM hO hb hs hx (Or.inr rfl) hr).1
    have hp : P.pick b true = some str := hs
    rw [progO_call, hp] at h
    exact h

/-- **(PROG) by arguments, the indirect calls below the fuel of the run.** -/
theorem prog_args_le {N : Nat} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT gul m [] u f = some r → nk u f gul = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {vals : List Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.nary b = some str) (hx : SkaModel.Fits b.less x)
    (hv : split str.need x = some vals) (hr : nommF libT gul code m t x nm = some r)
    (hm : m ≤ N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str vals t gul).map (·.1)) = blur (some r) := by
  cases m with
  | zero => cases hr
  | succ j =>
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hsub : ∀ (b : Bell) (nm : Nomm) (x y : Noun) (t : Trace) (r : Tone) (i : Nat), i < j + 1 + 1 →
        P.hasMono b = true → code b = some nm → SkaModel.Fits b.less x →
        ((∃ nd, P.need b = some nd ∧ Reb nd b.less x y) ∨ x = y) →
        nommF libT gul code i t x nm = some r →
        sameAnswer ((progO P nk (d' + 1)).call () b true [y] t gul) (some (r, ())) := by
      intro b nm x y t r i hi hm' hb hx hxy hr
      cases i with
      | zero => cases hr
      | succ i' =>
        obtain ⟨str', hs'⟩ := Option.isSome_iff_exists.1 hm'
        exact progO_soft (gul := gul) hc hfol hdet hcl hM (prog_oracle hc hfol hdet hcl hA hM hnk i' (by omega) d' (by omega))
          hb hs' hx hxy hr
    have hO : OracleOn (gul := gul) (progO P nk (d' + 1)) code P.need P.hasMono (j + 1) 1 :=
      { args := fun st b nm x vals t r i hi =>
          (prog_oracle (gul := gul) hc hfol hdet hcl hA hM hnk j (by omega) (d' + 1) (by omega)).args st b nm x vals t r i hi
        subj := fun st b nm x t r i hi hm' hb hx hr => hsub b nm x x t r i hi hm' hb hx (Or.inr rfl) hr
        soft := fun st b nm nd x y t r i hi hm' hb hn hx hxy hr =>
          hsub b nm x y t r i hi hm' hb hx (Or.inl ⟨nd, hn, hxy⟩) hr
        nok := fun st u f r i hi hr => by
          rw [progO_nok, hnk u f r i (by omega) hr]
          rfl
        trace := progO_trace P nk (d' + 1) }
    have h := (progO_args (gul := gul) (vals := vals) hc hfol hdet hcl hA hO hb hx (by simp [Prog.need, hs, hv]) hr).1
    have hp : P.pick b false = some str := hs
    rw [progO_call, hp] at h
    exact h

/-- **(PROG) by subject on the tops of the track, the indirect calls below the fuel of the run.** -/
theorem prog_top_subj_le {N : Nat} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hNa : ∀ b nm str, code b = some nm → P.nary b = some str → NaryOK (gul := gul) P.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT gul m [] u f = some r → nk u f gul = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (hr : nommF libT gul code m t x nm = some r) (hm : m ≤ N) (hd : 2 * m ≤ d + 2) :
    blur ((execEntry libT (progO P nk d) () str [x] t gul).map (·.1)) = blur (some r) :=
  prog_subj_le (gul := gul) hc hfol hdet hcl (finAt_table hc hNa) (finMonoAt_table hc hMo) hnk hb hs hx hr hm hd

/-- **(PROG) by arguments on the tops of the track, the indirect calls below the fuel of the run.** -/
theorem prog_top_args_le {N : Nat} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hNa : ∀ b nm str, code b = some nm → P.nary b = some str → NaryOK (gul := gul) P.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT gul m [] u f = some r → nk u f gul = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {vals : List Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.nary b = some str) (hx : SkaModel.Fits b.less x)
    (hv : split str.need x = some vals) (hr : nommF libT gul code m t x nm = some r)
    (hm : m ≤ N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str vals t gul).map (·.1)) = blur (some r) :=
  prog_args_le (gul := gul) hc hfol hdet hcl (finAt_table hc hNa) (finMonoAt_table hc hMo) hnk hb hs hx hv hr hm hd

end Le

/-! ## 3. The induction of the assembly -/

section Assembly

variable {σ : Type} (poke : σ → Ovum → Option (SkaModel.Prod TM × σ)) (Inv : σ → Prop) (Ext : σ → σ → Prop)
  (PG : σ → Prog)

/-- **The forward contract at the indirect call, below the fuel `N`.** -/
def NokFwd (N : Nat) (gul : Noun := A 0) : Prop :=
  ∀ (st : σ) (u f : Noun) (m : Nat) (r : Tone), Inv st → m < N → minkF libT gul m [] u f = some r →
    ∃ ton st', EvalTop libT poke st u f (A 0) ton st' ∧ blur (some ton) = blur (some r) ∧ Inv st' ∧ Ext st st'

/-- **The backward contract at the indirect call, at the depth `k` of the interpreter.** -/
def NokBwd (k : Nat) (gul : Noun := A 0) : Prop :=
  ∀ (st : σ) (u f : Noun) (ton : Tone) (st' : σ), Inv st →
    (interp libT poke k).nok st u f gul = some (ton, st') →
    (∃ r m, minkF libT gul m [] u f = some r ∧ blur (some ton) = blur (some r)) ∧ Inv st' ∧ Ext st st'

/-- **(FULL)**: what `+eval-top` asks of a `%full` poke before it runs its code (totality track: the poke
returns; the `%ir` has one argument, the need `this`, a block 0 with no parameter). -/
def FullF : Prop :=
  ∀ (st : σ) (u f1 f2 : Noun), Inv st → isBare (Noun.cell f1 f2) = false →
    ∃ b c new st1 bk, poke st (Ovum.full u (Noun.cell f1 f2)) = some (SkaModel.Prod.ir b c new, st1) ∧
      c.nargs = 1 ∧ c.need = NeedOrd.this ∧ HoonMap.get c.blocks 0 = some bk ∧ bk.par = []

/-- **(PROG) at the code of a `%full` poke**: where the reference returns on `[u f]` with a fuel `m ≤ N`, `f` not
under `%bare` (the interpreter does not compile such a formula), the hybrid of the table behind the poke, with the
reference below `N` at the indirect calls, returns the same on the code of the poke, up to the content of mean
frames.  The first half of it is `nommA_fwd_cap` (`FinNommCap.lean`): the reference by nomm over the answers
capped at `N - 1` returns; the second is (PROG) over such answers. -/
def ProgF (gul : Noun := A 0) : Prop :=
  ∀ (N : Nat) (st : σ) (u f : Noun) (b : Bell) (c : Straight TM) (new : Noun) (st1 : σ) (m : Nat) (r : Tone),
    Inv st → poke st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st1) → isBare f = false → m ≤ N →
    minkF libT gul m [] u f = some r →
    ∃ d r0, execEntry libT (progO (PG st1) (nkBelow N) d) () c [u] [] gul = some (r0, ()) ∧
      blur (some r0) = blur (some r)

/-- **The interpreter simulates the hybrid** at the code of a `%full` poke, where the forward contract holds
below `N`: the place where the table grows. -/
def SimF (gul : Noun := A 0) : Prop :=
  ∀ (N : Nat), NokFwd (gul := gul) poke Inv Ext N →
    ∀ (st : σ) (u f : Noun) (b : Bell) (c : Straight TM) (new : Noun) (st1 : σ) (d : Nat) (r0 : Tone),
      Inv st → poke st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st1) →
      execEntry libT (progO (PG st1) (nkBelow N) d) () c [u] [] gul = some (r0, ()) →
      ∃ k ton st', execEntry libT (interp libT poke k) st1 c [u] [] gul = some (ton, st') ∧
        blur (some ton) = blur (some r0) ∧ Inv st' ∧ Ext st st'

/-- **The converse of (PROG) at the code of a `%full` poke** (backward track): what the hybrid with the reference
at the indirect calls returns on the code of the poke, the reference returns on `[u f]`. -/
def ProgB (gul : Noun := A 0) : Prop :=
  ∀ (st : σ) (u f : Noun) (b : Bell) (c : Straight TM) (new : Noun) (st1 : σ) (d : Nat) (r0 : Tone),
    Inv st → poke st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st1) →
    execEntry libT (progO (PG st1) nkRef d) () c [u] [] gul = some (r0, ()) →
    ∃ r m, minkF libT gul m [] u f = some r ∧ blur (some r0) = blur (some r)

/-- **The hybrid simulates the interpreter** at the code of a `%full` poke, where the backward contract holds at
the depth `k`. -/
def SimB (gul : Noun := A 0) : Prop :=
  ∀ (k : Nat), NokBwd (gul := gul) poke Inv Ext k →
    ∀ (st : σ) (u f : Noun) (b : Bell) (c : Straight TM) (new : Noun) (st1 st' : σ) (ton : Tone),
      Inv st → poke st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st1) →
      execEntry libT (interp libT poke k) st1 c [u] [] gul = some (ton, st') →
      (∃ d r0, execEntry libT (progO (PG st1) nkRef d) () c [u] [] gul = some (r0, ()) ∧
        blur (some ton) = blur (some r0)) ∧ Inv st' ∧ Ext st st'

variable {poke Inv Ext PG}

/-- `+eval-top` at a formula that is a cell and not under `%bare`, where the poke returns what (FULL) says: the
run of the code of the poke. -/
theorem nok_full {k : Nat} {st st1 : σ} {u f1 f2 new : Noun} {b : Bell} {c : Straight TM} {bk : Blob}
    (hb : isBare (Noun.cell f1 f2) = false)
    (hp : poke st (Ovum.full u (Noun.cell f1 f2)) = some (SkaModel.Prod.ir b c new, st1)) (h1 : c.nargs = 1)
    (h2 : c.need = NeedOrd.this) (h3 : HoonMap.get c.blocks 0 = some bk) (h4 : bk.par = []) :
    (interp libT poke (k + 1)).nok st u (Noun.cell f1 f2) (A 0) =
      execEntry libT (interp libT poke k) st1 c [u] [] (A 0) := by
  show topBody libT poke (interp libT poke k) k st u (Noun.cell f1 f2) (A 0) = _
  simp only [topBody, hb, hp, h1, h2, h3, h4, execEntry, Option.bind_some, and_self, if_true,
    Bool.false_eq_true, if_false]

theorem minkF_atom {m : Nat} {u : Noun} {a : Nat} {r : Tone}
    (h : minkF libT gul m [] u (Noun.atom a) = some r) : r = Tone.two [] := by
  cases m with
  | zero => cases h
  | succ j =>
    simp only [minkF, minkStep] at h
    exact (Option.some.inj h).symm

/-- **The forward step.**  The measure is the fuel of the reference. -/
theorem nokFwd_succ (hrefl : ∀ st, Ext st st) (hfull : FullF poke Inv) (hprog : ProgF (gul := (A 0)) poke Inv PG)
    (hsim : SimF (gul := (A 0)) poke Inv Ext PG) {N : Nat} (hN : NokFwd (gul := (A 0)) poke Inv Ext N) : NokFwd (gul := (A 0)) poke Inv Ext (N + 1) := by
  intro st u f m r hI hm hr
  cases f with
  | atom a =>
    have := minkF_atom (gul := A 0) hr
    subst this
    exact ⟨Tone.two [], st, ⟨1, rfl⟩, rfl, hI, hrefl st⟩
  | cell f1 f2 =>
    cases hb : isBare (Noun.cell f1 f2) with
    | true =>
      refine ⟨r, st, ⟨m + 1, ?_⟩, rfl, hI, hrefl st⟩
      show topBody libT poke (interp libT poke m) m st u (Noun.cell f1 f2) (A 0) = _
      simp only [topBody, hb, if_true, hr, Option.map_some]
    | false =>
      obtain ⟨b, c, new, st1, bk, hp, h1, h2, h3, h4⟩ := hfull st u f1 f2 hI hb
      obtain ⟨d, r0, he, hbl⟩ := hprog N st u _ b c new st1 m r hI hp hb (by omega) hr
      obtain ⟨k, ton, st', hk, hbl', hI', hE⟩ := hsim N hN st u _ b c new st1 d r0 hI hp he
      exact ⟨ton, st', ⟨k + 1, by rw [nok_full hb hp h1 h2 h3 h4]; exact hk⟩, hbl'.trans hbl, hI', hE⟩

/-- **The forward contract at the indirect call, at every fuel.** -/
theorem nokFwd_all (hrefl : ∀ st, Ext st st) (hfull : FullF poke Inv) (hprog : ProgF (gul := (A 0)) poke Inv PG)
    (hsim : SimF (gul := (A 0)) poke Inv Ext PG) : ∀ N, NokFwd (gul := (A 0)) poke Inv Ext N
  | 0 => fun _ _ _ _ _ _ hm _ => absurd hm (Nat.not_lt_zero _)
  | N + 1 => nokFwd_succ hrefl hfull hprog hsim (nokFwd_all hrefl hfull hprog hsim N)

/-- **The backward step.**  The measure is the depth of the interpreter. -/
theorem nokBwd_succ (hrefl : ∀ st, Ext st st) (hprog : ProgB (gul := (A 0)) poke Inv PG) (hsim : SimB (gul := (A 0)) poke Inv Ext PG)
    {k : Nat} (hk : NokBwd (gul := (A 0)) poke Inv Ext k) : NokBwd (gul := (A 0)) poke Inv Ext (k + 1) := by
  intro st u f ton st' hI h
  have h' : topBody libT poke (interp libT poke k) k st u f (A 0) = some (ton, st') := h
  cases f with
  | atom a =>
    simp only [topBody] at h'
    cases h'
    exact ⟨⟨Tone.two [], 1, rfl, rfl⟩, hI, hrefl st⟩
  | cell f1 f2 =>
    cases hb : isBare (Noun.cell f1 f2) with
    | true =>
      simp only [topBody, hb, if_true] at h'
      cases hm : minkF libT (A 0) k [] u (Noun.cell f1 f2) with
      | none => rw [hm] at h'; cases h'
      | some r =>
        rw [hm] at h'
        cases h'
        exact ⟨⟨_, k, hm, rfl⟩, hI, hrefl st⟩
    | false =>
      simp only [topBody, hb, Bool.false_eq_true, if_false] at h'
      cases hp : poke st (Ovum.full u (Noun.cell f1 f2)) with
      | none => rw [hp] at h'; cases h'
      | some pr =>
        obtain ⟨p, st1⟩ := pr
        rw [hp] at h'
        simp only [Option.bind_some] at h'
        cases p with
        | ir b c new =>
          simp only at h'
          split at h'
          · rename_i hc
            cases h3 : HoonMap.get c.blocks 0 with
            | none => rw [h3] at h'; cases h'
            | some bk =>
              rw [h3] at h'
              simp only [Option.bind_some] at h'
              split at h'
              · have he : execEntry libT (interp libT poke k) st1 c [u] [] (A 0) = some (ton, st') := by
                  simp only [execEntry, h3, Option.bind_some]
                  exact h'
                obtain ⟨⟨d, r0, hd, hbl⟩, hI', hE⟩ := hsim k hk st u _ b c new st1 st' ton hI hp he
                obtain ⟨r, m, hr, hbl'⟩ := hprog st u _ b c new st1 d r0 hI hp hd
                exact ⟨⟨r, m, hr, hbl.trans hbl'⟩, hI', hE⟩
              · cases h'
          · cases h'
        | _ => cases h'

/-- **The backward contract at the indirect call, at every depth.** -/
theorem nokBwd_all (hrefl : ∀ st, Ext st st) (hprog : ProgB (gul := (A 0)) poke Inv PG) (hsim : SimB (gul := (A 0)) poke Inv Ext PG) :
    ∀ k, NokBwd (gul := (A 0)) poke Inv Ext k
  | 0 => fun _ _ _ _ _ _ h => by cases h
  | k + 1 => nokBwd_succ hrefl hprog hsim (nokBwd_all hrefl hprog hsim k)

/-- **Both halves on one number**: the fuel of the reference for the forward half, the depth of the interpreter
for the backward half.  The halves do not use each other. -/
theorem nok_both (hrefl : ∀ st, Ext st st) (hfull : FullF poke Inv) (hprogF : ProgF (gul := (A 0)) poke Inv PG)
    (hsimF : SimF (gul := (A 0)) poke Inv Ext PG) (hprogB : ProgB (gul := (A 0)) poke Inv PG) (hsimB : SimB (gul := (A 0)) poke Inv Ext PG) (n : Nat) :
    NokFwd (gul := (A 0)) poke Inv Ext n ∧ NokBwd (gul := (A 0)) poke Inv Ext n :=
  ⟨nokFwd_all hrefl hfull hprogF hsimF n, nokBwd_all hrefl hprogB hsimB n⟩

/-! ## 4. The code of the poke in the table; (PROG) at the poke over the reference -/

/-- **The code of a `%full` poke is an entry by subject of the table behind it**: of a bell that the subject
fits, whose formula is the formula of the ovum.  The poke hands out `+optimize` of the `mono.cache` entry, so `PG`
is to be the table of the OPTIMIZED straights (of the caches, or of the totality track's ghost table). -/
def FullMono (CD : σ → Bell → Option Nomm) : Prop :=
  ∀ (st : σ) (u f : Noun) (b : Bell) (c : Straight TM) (new : Noun) (st1 : σ), Inv st →
    poke st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st1) →
    ∃ b' nm, CD st1 b' = some nm ∧ (PG st1).mono b' = some c ∧ SkaModel.Fits b'.less u ∧ b'.fol = f

/-- **At a bell of the table the reference by nomm is the reference by formula** on the subjects that fit the
bell (`nomm_agree`), in both directions.  THE FUELS DIFFER: the nomm of `[9 a c]` is a `%7` over a `%2`, so it
needs one more than `+mink` at every such call (executed, `fin/r16/W9.lean`: `[9 2 0 1]` on `[[1 42] 0]` returns
at the fuel 2 by formula and at 3 by nomm), and a folded part needs less. -/
theorem code_agree {code : Bell → Option Nomm} (hc : CodeOK libT code) {b' : Bell} {nm : Nomm} {u gul : Noun}
    (hcd : code b' = some nm) (hfit : SkaModel.Fits b'.less u) (t : Trace) (r : Tone) :
    (∃ n, minkF libT gul n t u b'.fol = some r) ↔ ∃ m, nommF libT gul code m t u nm = some r :=
  nomm_agree libT gul code hc (hc b' nm hcd) hfit t r

/-- **(PROG) at the code of a `%full` poke, over the reference**: where the reference returns on `[u f]`, the
hybrid of the table behind the poke with the REFERENCE at the indirect calls (`nkRef`, no bound) returns the same
on the code of the poke, up to the content of mean frames. -/
def ProgRef (gul : Noun := A 0) : Prop :=
  ∀ (st : σ) (u f : Noun) (b : Bell) (c : Straight TM) (new : Noun) (st1 : σ) (m : Nat) (r : Tone),
    Inv st → poke st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st1) →
    minkF libT gul m [] u f = some r →
    ∃ d r0, execEntry libT (progO (PG st1) nkRef d) () c [u] [] gul = some (r0, ()) ∧
      blur (some r0) = blur (some r)

/-- **`ProgRef` from (PROG) of the table of every state behind a `%full` poke.**  This is NOT `ProgF`: `ProgF`
bounds the indirect calls of the hybrid by the fuel of the reference BY FORMULA, and (PROG) bounds them by the fuel
of the reference BY NOMM, which is larger (`code_agree`).  `ProgF` needs the forward agreement of the nomm with
`+mink` with the indirect calls answered below the fuel of `+mink`, and (PROG) over such answers: both wait for
the law (RUN) over call answers. -/
theorem progRef_of_mono {CD : σ → Bell → Option Nomm} (hmono : FullMono (poke := poke) (Inv := Inv) (PG := PG) CD)
    (htab : ∀ (st : σ) (u f : Noun) (b : Bell) (c : Straight TM) (new : Noun) (st1 : σ), Inv st →
      poke st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st1) →
      CodeOK libT (CD st1) ∧ FolOK (gul := gul) (CD st1) ∧ NeedDet (gul := gul) (CD st1) (PG st1).need ∧ (PG st1).Closed ∧
        (∀ b nm str, CD st1 b = some nm → (PG st1).nary b = some str → NaryOK (gul := gul) (PG st1).need (CD st1) b nm str) ∧
        (∀ b nm str, CD st1 b = some nm → (PG st1).mono b = some str → MonoOK (gul := gul) (PG st1).need (CD st1) nm str)) :
    ProgRef (gul := gul) (poke := poke) (Inv := Inv) (PG := PG) := by
  intro st u f b c new st1 m r hI hp hr
  obtain ⟨b', nm, hcd, hmo, hfit, hfol⟩ := hmono st u f b c new st1 hI hp
  obtain ⟨hc, hfolOK, hdet, hcl, hNa, hMo⟩ := htab st u f b c new st1 hI hp
  subst hfol
  obtain ⟨m', hm'⟩ := (code_agree hc hcd hfit [] r).1 ⟨m, hr⟩
  have h := prog_top_subj (gul := gul) (nk := nkRef) (N := m' + 1) (d := 2 * m') hc hfolOK hdet hcl hNa hMo
    (fun u f r m _ hr => nkRef_fwd hr) hcd hmo hfit hm' (by omega) (by omega)
  cases he : execEntry libT (progO (PG st1) nkRef (2 * m')) () c [u] [] gul with
  | none => rw [he] at h; cases r <;> simp [RunSpec.blur] at h
  | some x =>
    obtain ⟨r0, ⟨⟩⟩ := x
    rw [he] at h
    exact ⟨2 * m', r0, he, h⟩

end Assembly

#print axioms nkRef_fwd
#print axioms prog_top_subj_le
#print axioms prog_top_args_le
#print axioms nok_both
#print axioms code_agree
#print axioms progRef_of_mono

end Formalization.SkaModel.RunSpec
