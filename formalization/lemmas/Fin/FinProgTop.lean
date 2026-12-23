import lemmas.Fin.FinProg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (PROG) on the tops of the track (track FIN, run seven, 2026-12-20)

`FinProg.lean` proves (PROG) from two hypotheses about the entries of the table of compiled code: `FinAt` of every
straight by arguments and `FinMonoAt` of every straight by subject.  This file puts the tops of the track under
them, for a table whose every entry is the model's compile (`memberDone` by arguments, `unaryDone` by subject).

**What is discharged.**  `FinMonoAt` of every entry by subject: `finMonoAt_table`, from `fin_mono`
(`FinMono.lean`).  `FinAt` of every entry by arguments: `finAt_table`, from the tops at `mono` `|` (`fin_of_cls`,
`fin_of_cls_pes`, `FinAdapt.lean`).  So `prog_top_oracle`, `prog_top_args`, `prog_top_subj` are (PROG) with `hM`
and `hA` gone.  For a table that has code by subject only, nothing about an entry is left: `prog_mono_only`.

**History of `hA` (run seven to run two of track RL2).**  Until the round of 2026-12-20 the tops at `mono` `|`
concluded `FinAtS`: `FinAt` with `OracleSame O need` taken of the oracle (the oracle answers a call by subject
alike on two subjects that have the same parts at the need of the bell; `lemmas/Run/OracleAt.lean`), because the
fall of `+soft-emit` called the bell on a subject REBUILT from the parts of the need.  The oracle of the compiled
program is not `OracleSame` on subjects that do not fit the sock of the bell (the smallest pair, executed on the
model, `fin/prog/W3.lean`: the bell `[[5 *] [4 0 2]]`, `Gap.bW`), so (PROG) could not take `FinAtS` and `hA`
stayed a hypothesis.  The round made `+soft-cons` walk the noun of the cuts along the need, so the fall calls the
bell on the subject ITSELF; the one-call laws of `lemmas/RunS` conclude the equal subject (track RL2, run two) and
read `OracleAt` alone; `FinAtS` and `OracleSame` have left the tops.

**Premises, all of them, by theorem.**

* `prog_top_oracle`, `prog_top_args`, `prog_top_subj`: `CodeOK libT code` (the analysis: the table is annotated
  nomm); `FolOK code` ((FOL) of the table, the analysis); `NeedDet code P.need` (OURS: the reference does not see
  what `+soft-cons` changes on a subject that fits; a statement about `nommF` and the need alone); `P.Closed`
  (OURS: every bell that a code of the table calls by subject has a code by subject; the Hoon compiles on demand);
  `hNa`, `NaryOK` of every entry by arguments (below); `hMo`, `MonoOK` of every entry by subject (below);
  `hnk` (the indirect call answers as `+mink` does below a bound).
* `MonoOK need code nm str`: an environment `env` and a soundness table `snd` with the needs of `env` among the
  needs of the table, `EnvOK env snd code` (the premises of (RUN) about the environment: (PURE), `SoundAt`,
  (SURE)), and `unaryDone env snd nm = some str` (the model's compile by subject; read against the Hoon, its tie
  to the pill is not possible on this tree, report section 37).
* `NaryOK need code b nm str` (what `finAt_table` takes of an entry by arguments): `env`, `snd` as above;
  `SureRead env code` (how `env.sure` is built); `Cls env snd code false sf none nm` (the closure of the cases of
  (RUN) at `mono` `|`); `memberDone env snd b nm keep was prev topB = some out` with `out.str = str` (the model's
  compile by arguments); and at the states of that compile: (CAPE-NORM) `capeNorm S.cape` (HOON: the cape of a
  bell holds no `[| |]`), and at a pessimized shape that the environment knows the need of the bell itself
  (`env.need b = some str.need`: the fall calls the bell by subject).

The environment is one per entry, not one per table: the Hoon compiles SCC by SCC and each compile sees the needs
that are there then.  `OracleAt` at the needs of the table gives it at fewer needs (`OracleAt.need_le`), so a
law at the needs of an entry's environment is a law at the needs of the table. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. More needs ask more of the oracle -/

/-- `OracleAt` at a table of needs gives `OracleAt` at a table that has fewer of them. -/
theorem OracleAt.need_le {O : Oracle σ} {code : Bell → Option Nomm} {need need' : Bell → Option NeedOrd}
    {n k : Nat} (h : OracleAt (gul := gul) O code need n k) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    OracleAt (gul := gul) O code need' n k where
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
theorem FinAt.need_le {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinAt (gul := gul) need' code b nm str) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    FinAt (gul := gul) need code b nm str :=
  fun O st trace subj vals fuel hO => h O st trace subj vals fuel (hO.need_le hle)

theorem FinMonoAt.need_le {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : FinMonoAt (gul := gul) need' code nm str) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    FinMonoAt (gul := gul) need code nm str :=
  ⟨h.1, fun O st trace subj fuel hO => h.2 O st trace subj fuel (hO.need_le hle)⟩

/-! ## 2. An entry that is the model's compile -/

/-- **An entry by subject is the model's compile**: `unaryDone` in an environment whose needs are among the needs
of the table and that satisfies the premises of (RUN) about the environment. -/
def MonoOK (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ EnvOK (gul := gul) env snd code ∧ unaryDone env snd nm = some str

/-- **An entry by arguments is the model's compile, with what the tops still take of it**: `memberDone` in such
an environment, the closure of the cases of (RUN), and at the states of the compile (CAPE-NORM),
and at a pessimized shape the need of the bell itself in the environment. -/
def NaryOK (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) :
    Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sf : Bool) (keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (out : MemOut TM),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ EnvOK (gul := gul) env snd code ∧ SureRead (gul := gul) env code ∧
    Cls (gul := gul) env snd code false sf none nm ∧
    memberDone env snd b nm keep was prev topB = some out ∧ out.str = str ∧
    ∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes str),
      capeNorm S.cape = true ∧
      (pes.isSome = true → env.need b = some str.need)

/-- **(FIN) at `mono` `&` of an entry that is the model's compile**: `fin_mono` at the needs of the table. -/
theorem finMonoAt_of_mono {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (h : MonoOK (gul := gul) need code nm str) : FinMonoAt (gul := gul) need code nm str := by
  obtain ⟨env, snd, hle, hen, hu⟩ := h
  exact FinMonoAt.need_le (gul := gul) (fin_mono env snd code nm hc hen hu) hle

/-- **(FIN) of an entry by arguments that is the model's compile**: `fin_of_cls` where the shape is not
pessimized and `fin_of_cls_pes` where it is, at the needs of the table.  It concludes the `FinAt` that (PROG)
takes. -/
theorem finAt_of_nary {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (hcb : code b = some nm) (h : NaryOK (gul := gul) need code b nm str) :
    FinAt (gul := gul) need code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw⟩ := h
  subst hstr
  obtain ⟨pes, ⟨S⟩⟩ := memberDone_steps hm
  obtain ⟨hcn, hnb⟩ := hOw pes S
  cases pes with
  | none => exact FinAt.need_le (gul := gul) (fin_of_cls env snd code b nm hc hen hsr hcl S hcn) hle
  | some np =>
    exact FinAt.need_le (gul := gul) (fin_of_cls_pes env snd code b nm hc hen hsr hcl S hcn hcb (hnb rfl)) hle

/-! ## 3. The table -/

section Top

variable {code : Bell → Option Nomm} {P : Prog} {nk : Noun → Noun → Noun → Option Tone}

/-- **`hM` of (PROG) for a table whose every entry by subject is the model's compile.** -/
theorem finMonoAt_table (hc : CodeOK libT code)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK (gul := gul) P.need code nm str) :
    ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str :=
  fun b nm str hb hs => finMonoAt_of_mono (gul := gul) hc (hMo b nm str hb hs)

/-- **`hA` of (PROG) for a table whose every entry by arguments is the model's compile.** -/
theorem finAt_table (hc : CodeOK libT code)
    (hNa : ∀ b nm str, code b = some nm → P.nary b = some str → NaryOK (gul := gul) P.need code b nm str) :
    ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str :=
  fun b nm str hb hs => finAt_of_nary (gul := gul) hc hb (hNa b nm str hb hs)

/-- **(PROG), the oracle of the compiled program is right, with (FIN) of every entry discharged**: `prog_oracle`
for a table whose every entry is the model's compile (by subject: `MonoOK`; by arguments: `NaryOK`). -/
theorem prog_top_oracle {N : Nat} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hNa : ∀ b nm str, code b = some nm → P.nary b = some str → NaryOK (gul := gul) P.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT gul m [] u f = some r → nk u f gul = some r) :
    ∀ m, m < N → ∀ d, 2 * m ≤ d → OracleOn (gul := gul) (progO P nk d) code P.need P.hasMono (m + 1) 0 :=
  prog_oracle (gul := gul) hc hfol hdet hcl (finAt_table hc hNa) (finMonoAt_table hc hMo) hnk

/-- **(PROG) at a bell, by arguments, with (FIN) of every entry discharged.** -/
theorem prog_top_args {N : Nat} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hNa : ∀ b nm str, code b = some nm → P.nary b = some str → NaryOK (gul := gul) P.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT gul m [] u f = some r → nk u f gul = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {vals : List Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.nary b = some str) (hx : SkaModel.Fits b.less x)
    (hv : split str.need x = some vals) (hr : nommF libT gul code m t x nm = some r)
    (hm : m < N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str vals t gul).map (·.1)) = blur (some r) :=
  prog_args (gul := gul) hc hfol hdet hcl (finAt_table hc hNa) (finMonoAt_table hc hMo) hnk hb hs hx hv hr hm hd

/-- **(PROG) at a bell, by subject, with (FIN) of every entry discharged.** -/
theorem prog_top_subj {N : Nat} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hNa : ∀ b nm str, code b = some nm → P.nary b = some str → NaryOK (gul := gul) P.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT gul m [] u f = some r → nk u f gul = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (hr : nommF libT gul code m t x nm = some r) (hm : m < N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str [x] t gul).map (·.1)) = blur (some r) :=
  prog_subj (gul := gul) hc hfol hdet hcl (finAt_table hc hNa) (finMonoAt_table hc hMo) hnk hb hs hx hr hm hd

/-- **(PROG) for a table that has code by subject only: no hypothesis about an entry is left.**  Where no bell
has a straight by arguments no bell has a need, so `hNa` and (NEED-DET) hold of nothing, and the straight by
subject of a bell, entered on a subject that fits the bell with the compiled code of the callees to the depth `d`
for its calls, gives what the reference gives with the fuel `m`, up to the content of mean frames, when
`2 * m ≤ d + 1`.  The premises: `CodeOK`, (FOL), `P.Closed`, `MonoOK` of the entries, `hnk`. -/
theorem prog_mono_only {N : Nat} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) (hcl : P.Closed)
    (hno : ∀ b, P.nary b = Option.none)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOK (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, m < N → minkF libT gul m [] u f = some r → nk u f gul = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {r : Tone} {m d : Nat}
    (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (hr : nommF libT gul code m t x nm = some r) (hm : m < N) (hd : 2 * m ≤ d + 1) :
    blur ((execEntry libT (progO P nk d) () str [x] t gul).map (·.1)) = blur (some r) :=
  prog_top_subj (gul := gul) hc hfol
    (fun b' _ nd _ _ _ _ _ _ hn => by simp [Prog.need, hno b'] at hn) hcl
    (fun b' _ str' _ hs' => by rw [hno b'] at hs'; cases hs') hMo hnk hb hs hx hr hm hd

end Top

end Formalization.SkaModel.RunSpec
