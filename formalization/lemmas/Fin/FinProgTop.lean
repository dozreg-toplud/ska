import lemmas.Fin.FinProg

/-! # (PROG) on the tops of the track (track FIN, run seven, 2026-12-20)

`FinProg.lean` proves (PROG) from two hypotheses about the entries of the table of compiled code: `FinAt` of every
straight by arguments and `FinMonoAt` of every straight by subject.  This file puts the tops of the track under
them, for a table whose every entry is the model's compile (`memberDone` by arguments, `unaryDone` by subject).

**What is discharged.**  `FinMonoAt` of every entry by subject: `finMonoAt_table`, from `fin_mono`
(`FinMono.lean`).  So `prog_top_oracle`, `prog_top_args`, `prog_top_subj` are (PROG) with `hM` gone.  For a table
that has code by subject only, nothing about an entry is left: `prog_mono_only`.

**What is NOT discharged, and why (read this before using the file).**  The tops at `mono` `|` (`fin_of_cls`,
`fin_of_cls_pes`, `FinAdapt.lean`) conclude `FinAtS`, not `FinAt`: `FinAt` with one more thing taken of the
oracle, `OracleSame O need` (the oracle answers a call by subject alike on two subjects that have the same parts
at the need of the bell; `lemmas/Run/OracleAt.lean`).  `finAtS_table` states that for the whole table.  (PROG)
takes `FinAt`, and `prog_oracle` CANNOT take `FinAtS` in its place: in `progO_args` the law of an entry is used at
the oracle that runs the compiled callees (`hybO code P.hasMono j (progO P nk d)`), and that oracle is NOT
`OracleSame` on subjects that do not fit the sock of the bell.  The smallest pair (executed on the model,
`fin/prog/W3.lean`): the bell `[[5 *] [4 0 2]]` (`Gap.bW`), whose need by arguments is `%none` (the head is
baked); its code by subject (`unaryDone`) reads the subject itself and gives 7 on `[6 0]` and 8 on `[7 0]`; the
two subjects have the same parts at `%none`.  So `OracleSame (progO P nk d) P.need` is false at every depth
`d ≥ 1` on a table that holds this bell, and `FinAtS` of the entries says nothing about the program's own oracle.
This is finding 1 of run six (`Gap.not_oracleOK`) on the side of the code.  The pair `OracleAt` with `OracleSame`
is not empty (`Gap.oracleAt_same_model`: the oracle that answers as the reference does on the subject rebuilt to
the data of the sock), so `FinAtS` is not vacuous; it is a law about other oracles than the program's.  What
closes the distance is the open point (SOFT-EMIT) of the soft-call track: the three sites that still read
`OracleSame` (`RunS/RunSoftEmitFree0.lean`, `RunSoftEmitFlag1.lean`, `RunSoftEmitFree1.lean`) on the clause
`soft` of `OracleAt` alone; then the tops conclude `FinAt` and `hA` below is `finAtS_table` without the `S`.

**Premises, all of them, by theorem.**

* `prog_top_oracle`, `prog_top_args`, `prog_top_subj`: `CodeOK libT code` (the analysis: the table is annotated
  nomm); `FolOK code` ((FOL) of the table, the analysis); `NeedDet code P.need` (OURS: the reference does not see
  what `+soft-cons` changes on a subject that fits; a statement about `nommF` and the need alone); `P.Closed`
  (OURS: every bell that a code of the table calls by subject has a code by subject; the Hoon compiles on demand);
  `hA`, `FinAt` of every entry by arguments (OPEN, see above); `hMo`, `MonoOK` of every entry by subject (below);
  `hnk` (the indirect call answers as `+mink` does below a bound).
* `MonoOK need code nm str`: an environment `env` and a soundness table `snd` with the needs of `env` among the
  needs of the table, `EnvOK env snd code` (the premises of (RUN) about the environment: (PURE), `SoundAt`,
  (SURE)), and `unaryDone env snd nm = some str` (the model's compile by subject; read against the Hoon, its tie
  to the pill is not possible on this tree, report section 37).
* `NaryOK need code b nm str` (what `finAtS_table` takes of an entry by arguments): `env`, `snd` as above;
  `SureRead env code` (how `env.sure` is built); `Cls env snd code false sf none nm` (the closure of the cases of
  (RUN) at `mono` `|`); `memberDone env snd b nm keep was prev topB = some out` with `out.str = str` (the model's
  compile by arguments); and at the states of that compile: (CAPE-NORM) `capeNorm S.cape` (HOON: the cape of a
  bell holds no `[| |]`), `S1Rest env.need S.s1 S.nex` (five facts owed by the soft-call track), `SoftOwed S`
  (the simulation across `+coerce-lazy` where an entry of the need is at a soft label; waits on the author's
  ruling on the `.up` asks), and at a pessimized shape that the environment knows the need of the bell itself
  (`env.need b = some str.need`: the fall calls the bell by subject).

The environment is one per entry, not one per table: the Hoon compiles SCC by SCC and each compile sees the needs
that are there then.  `OracleAt` and `OracleSame` at the needs of the table give them at fewer needs
(`OracleAt.need_le`, `OracleSame.need_le`), so a law at the needs of an entry's environment is a law at the needs
of the table. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. More needs ask more of the oracle -/

/-- `OracleAt` at a table of needs gives `OracleAt` at a table that has fewer of them. -/
theorem OracleAt.need_le {O : Oracle σ} {code : Bell → Option Nomm} {need need' : Bell → Option NeedOrd}
    {n k : Nat} (h : OracleAt O code need n k) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    OracleAt O code need' n k where
  args := fun st b nm x vals t r m hm hb hx hv hr => h.args st b nm x vals t r m hm hb hx (by
    cases hn : need' b with
    | none => simp [hn] at hv
    | some nd => rw [hn] at hv; rw [hle b nd hn]; exact hv) hr
  subj := h.subj
  soft := fun st b nm nd x y t r m hm hb hn => h.soft st b nm nd x y t r m hm hb (hle b nd hn)
  nok := h.nok
  trace := h.trace

theorem OracleSame.need_le {O : Oracle σ} {need need' : Bell → Option NeedOrd} (h : OracleSame O need)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : OracleSame O need' :=
  fun st b nd x y t gul hn => h st b nd x y t gul (hle b nd hn)

/-- A law at fewer needs is a law at more. -/
theorem FinAtS.need_le {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinAtS need' code b nm str) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    FinAtS need code b nm str :=
  fun O st trace subj vals fuel hO hS => h O st trace subj vals fuel (hO.need_le hle) (hS.need_le hle)

theorem FinMonoAt.need_le {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : FinMonoAt need' code nm str) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    FinMonoAt need code nm str :=
  ⟨h.1, fun O st trace subj fuel hO => h.2 O st trace subj fuel (hO.need_le hle)⟩

/-! ## 2. An entry that is the model's compile -/

/-- **An entry by subject is the model's compile**: `unaryDone` in an environment whose needs are among the needs
of the table and that satisfies the premises of (RUN) about the environment. -/
def MonoOK (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ EnvOK env snd code ∧ unaryDone env snd nm = some str

/-- **An entry by arguments is the model's compile, with what the tops still take of it**: `memberDone` in such
an environment, the closure of the cases of (RUN), and at the states of the compile (CAPE-NORM), `S1Rest`,
`SoftOwed`, at a pessimized shape the need of the bell itself in the environment, and `WalkAt` (track RL2: the
run law of the calls of `+soft-done` whose code the round of 2026-12-20 changed, debt (WALK-LAW)). -/
def NaryOK (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM) :
    Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sf : Bool) (keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (out : MemOut TM),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ EnvOK env snd code ∧ SureRead env code ∧
    Cls env snd code false sf none nm ∧
    memberDone env snd b nm keep was prev topB = some out ∧ out.str = str ∧
    ∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes str),
      capeNorm S.cape = true ∧ S1Rest env.need S.s1 S.nex ∧ SoftOwed S ∧
      (pes.isSome = true → env.need b = some str.need) ∧ WalkAt env.need S.s3

/-- **(FIN) at `mono` `&` of an entry that is the model's compile**: `fin_mono` at the needs of the table. -/
theorem finMonoAt_of_mono {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (h : MonoOK need code nm str) : FinMonoAt need code nm str := by
  obtain ⟨env, snd, hle, hen, hu⟩ := h
  exact FinMonoAt.need_le (fin_mono env snd code nm hc hen hu) hle

/-- **(FIN) with `OracleSame` of an entry that is the model's compile**: `fin_of_cls` where the shape is not
pessimized and `fin_of_cls_pes` where it is, at the needs of the table.  It concludes `FinAtS`, not the `FinAt`
that (PROG) takes: see the head of the file. -/
theorem finAtS_of_nary {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (hcb : code b = some nm) (h : NaryOK need code b nm str) :
    FinAtS need code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw⟩ := h
  subst hstr
  obtain ⟨pes, ⟨S⟩⟩ := memberDone_steps hm
  obtain ⟨hcn, W, hS, hnb, hWk⟩ := hOw pes S
  cases pes with
  | none => exact FinAtS.need_le (fin_of_cls env snd code b nm hc hen hsr hcl S hcn W hS hWk) hle
  | some np =>
    exact FinAtS.need_le (fin_of_cls_pes env snd code b nm hc hen hsr hcl S hcn W hS hcb (hnb rfl) hWk) hle

/-! ## 3. The table -/

section Top

variable {code : Bell → Option Nomm} {P : Prog} {nk : Noun → Noun → Noun → Option Tone}

/-- **`hM` of (PROG) for a table whose every entry by subject is the model's compile.** -/
theorem finMonoAt_table (hc : CodeOK libT code)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK P.need code nm str) :
    ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt P.need code nm str :=
  fun b nm str hb hs => finMonoAt_of_mono hc (hMo b nm str hb hs)

/-- **What the tops give for a table whose every entry by arguments is the model's compile: `FinAtS`.**  This is
NOT `hA` of (PROG), which is `FinAt`: `FinAtS` takes `OracleSame` of the oracle, and the oracle of the compiled
program is not `OracleSame` on subjects that do not fit (the head of the file, with the smallest pair).  Stated
beside `finMonoAt_table` so that the distance is one letter and is seen. -/
theorem finAtS_table (hc : CodeOK libT code)
    (hNa : ∀ b nm str, code b = some nm → P.nary b = some str → NaryOK P.need code b nm str) :
    ∀ b nm str, code b = some nm → P.nary b = some str → FinAtS P.need code b nm str :=
  fun b nm str hb hs => finAtS_of_nary hc hb (hNa b nm str hb hs)

/-- **(PROG), the oracle of the compiled program is right, with (FIN) at `mono` `&` discharged**: `prog_oracle`
for a table whose every entry by subject is the model's compile.  `hA`, (FIN) by fuel of the entries by
arguments, stays a hypothesis: the tops give `FinAtS` for them (`finAtS_table`), not `FinAt`. -/
theorem prog_top_oracle {N : Nat} (hc : CodeOK libT code) (hfol : FolOK code) (hdet : NeedDet code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt P.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT (A 0) m [] u f = some r → nk u f (A 0) = some r) :
    ∀ m, m < N → ∀ d, 2 * m ≤ d → OracleOn (progO P nk d) code P.need P.hasMono (m + 1) 0 :=
  prog_oracle hc hfol hdet hcl hA (finMonoAt_table hc hMo) hnk

/-- **(PROG) at a bell, by arguments, with (FIN) at `mono` `&` discharged.** -/
theorem prog_top_args {N : Nat} (hc : CodeOK libT code) (hfol : FolOK code) (hdet : NeedDet code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt P.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT (A 0) m [] u f = some r → nk u f (A 0) = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {vals : List Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.nary b = some str) (hx : SkaModel.Fits b.less x)
    (hv : split str.need x = some vals) (hr : nommF libT (A 0) code m t x nm = some r)
    (hm : m < N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str vals t (A 0)).map (·.1)) = blur (some r) :=
  prog_args hc hfol hdet hcl hA (finMonoAt_table hc hMo) hnk hb hs hx hv hr hm hd

/-- **(PROG) at a bell, by subject, with (FIN) at `mono` `&` discharged.** -/
theorem prog_top_subj {N : Nat} (hc : CodeOK libT code) (hfol : FolOK code) (hdet : NeedDet code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt P.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT (A 0) m [] u f = some r → nk u f (A 0) = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (hr : nommF libT (A 0) code m t x nm = some r) (hm : m < N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str [x] t (A 0)).map (·.1)) = blur (some r) :=
  prog_subj hc hfol hdet hcl hA (finMonoAt_table hc hMo) hnk hb hs hx hr hm hd

/-- **(PROG) for a table that has code by subject only: no hypothesis about an entry is left.**  Where no bell
has a straight by arguments no bell has a need, so `hA` and (NEED-DET) hold of nothing, and the straight by
subject of a bell, entered on a subject that fits the bell with the compiled code of the callees to the depth `d`
for its calls, gives what the reference gives with the fuel `m`, up to the content of mean frames, when
`2 * m ≤ d + 1`.  The premises: `CodeOK`, (FOL), `P.Closed`, `MonoOK` of the entries, `hnk`. -/
theorem prog_mono_only {N : Nat} (hc : CodeOK libT code) (hfol : FolOK code) (hcl : P.Closed)
    (hno : ∀ b, P.nary b = Option.none)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT (A 0) m [] u f = some r → nk u f (A 0) = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (hr : nommF libT (A 0) code m t x nm = some r) (hm : m < N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str [x] t (A 0)).map (·.1)) = blur (some r) :=
  prog_top_subj hc hfol
    (fun b' _ nd _ _ _ _ _ _ hn => by simp [Prog.need, hno b'] at hn) hcl
    (fun b' _ str' _ hs' => by rw [hno b'] at hs'; cases hs') hMo hnk hb hs hx hr hm hd

end Top

end Formalization.SkaModel.RunSpec
