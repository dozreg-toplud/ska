import lemmas.Fin.FinProgDef

/-! # Why the oracle of the laws is `OracleAt`: two witnesses against `OracleOK` (track FIN, run six, 2026-12-20)

**Witness 1** (`not_oracleOK`): `OracleOK` (`Run/LawRun.lean`) has NO MODEL on a table with a baked part that the
nomm reads.  Its first clause is not restricted to the subjects that fit the bell, and the need of a callee is the
need of its straight (`+callee-need`, Hoon 4575), from which `+bake-need` (Hoon 3770) has taken the leaves that
the sock knows.  The bell `[sock [5 *]] [4 0 2]` with the nomm `n4 (n0 2)`: the model of `member` gives it the
need `%none` and the body `imm 5 r2; mov r2 r1; inc r1 r0` (executed, `fin/prog/W1.lean`); the reference gives 7
on `[6 0]` and 8 on `[7 0]`, and both split by `%none` to no argument, so the oracle's one answer to the call with
no argument would have to be both.  On such a table (RUN), (FIN) and `fin_mono` hold of no oracle.

**Witness 2** (`fin_selfcall`, `prog_selfcall`, together `fin_not_prog`): the recursion does not follow from laws
that quantify over the oracles that are right at EVERY fuel.  The table of one bell `[1 1]` (nomm `n1 1`, need
`%none`) and, for its code, one block that is a tail call of the bell itself, `jmp b ~`.  Under any `OracleOK`
oracle the call returns 1, so the code satisfies `Fin`; the program made of this code returns at no depth.  So no
theorem "`Fin` of every bell, hence the oracle of the compiled callees is `OracleOK`" exists: the law must bound
the oracle by the fuel of the run (`OracleAt`, `FinAt`). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec.Gap

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## Witness 1 -/

/-- **`OracleOK` forces the reference to be blind outside the need on ALL subjects**: two subjects with the same
split by the need of a bell, on which the nomm of the bell returns, get the same outcome up to mean frames. -/
theorem oracleOK_same_split {O : Oracle σ} {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}
    (h : OracleOK O code need) (st : σ) {b : Bell} {nm : Nomm} {nd : NeedOrd} {x y : Noun} {vals : List Noun}
    {t : Trace} {gul : Noun} {m m' : Nat} {r r' : Tone}
    (hb : code b = some nm) (hn : need b = some nd) (hx : split nd x = some vals) (hy : split nd y = some vals)
    (h1 : nommF libT gul code m t x nm = some r) (h2 : nommF libT gul code m' t y nm = some r') :
    blur (some r) = blur (some r') := by
  have a1 := (h.1 st b nm x vals t gul r m hb (by rw [hn]; exact hx) h1).1.1
  have a2 := (h.1 st b nm y vals t gul r' m' hb (by rw [hn]; exact hy) h2).1.1
  rw [a1] at a2
  simpa using a2

/-- The sock `[5 *]`: the head is known, the tail is not. -/
def lessW : Sock := Sock.mk (Cape.cell Cape.yes Cape.no) (C (A 5) (A 0))
/-- The bell `[sock [5 *]] [4 0 2]`. -/
def bW : Bell := ⟨lessW, C (A 4) (C (A 0) (A 2))⟩
def nmW : Nomm := Nomm.n4 (Nomm.n0 2)
def codeW : Bell → Option Nomm := fun b => if b = bW then some nmW else Option.none
/-- The need that the model of `member` gives the bell (`memberDone`, executed): the head is baked. -/
def needW : Bell → Option NeedOrd := fun b => if b = bW then some NeedOrd.none else Option.none

/-- **No oracle satisfies `OracleOK` on the table of `bW`.** -/
theorem not_oracleOK (O : Oracle σ) (st : σ) : ¬ OracleOK O codeW needW := by
  intro h
  have := oracleOK_same_split (x := C (A 6) (A 0)) (y := C (A 7) (A 0)) (vals := []) (t := []) (gul := A 0)
    (m := 5) (m' := 5) (r := Tone.zero (A 7)) (r' := Tone.zero (A 8)) h st (b := bW) (nm := nmW)
    (nd := NeedOrd.none) (by simp [codeW]) (by simp [needW]) rfl rfl (by decide) (by decide)
  simp [blur] at this

/-! ## Witness 2 -/

/-- The bell `[1 1]` under the sock that knows nothing. -/
def bG : Bell := ⟨Sock.dunno, C (A 1) (A 1)⟩
def nmG : Nomm := Nomm.n1 (A 1)
def codeG : Bell → Option Nomm := fun b => if b = bG then some nmG else Option.none
/-- One block: a tail call of the bell itself, by arguments, with no argument. -/
def blkG : Blob := ⟨[], [], Termin.jmp bG []⟩
def strG : Straight TM := ⟨NeedOrd.none, 0, HoonMap.put HoonMap.empty 0 blkG⟩
def envG : CallEnv :=
  ⟨fun b => if b = bG then some NeedOrd.none else Option.none, fun _ => NeedOrd.none, fun _ => false,
   fun _ => Option.none, fun _ => some false, fun _ _ _ _ _ => false⟩
/-- The program: the code of the bell, by arguments. -/
def progG : Prog := ⟨fun b => if b = bG then some strG else Option.none, fun _ => Option.none⟩

theorem codeOK_G : CodeOK libT codeG := by
  intro bl nb h
  by_cases hb : bl = bG
  · subst hb
    have h' : nmG = nb := by simpa [codeG] using h
    subst h'
    exact Annot.n1
  · simp [codeG, hb] at h

/-- The code is its call. -/
theorem execEntry_G (O : Oracle σ) (st : σ) (vals : List Noun) (t : Trace) (scry : Noun) :
    execEntry libT O st strG vals t scry = O.call st bG false [] t scry := by
  rw [execEntry_runFrom, runFrom_eq]
  have hg : HoonMap.get strG.blocks (jmp0 0).there = some blkG := by
    simp [strG, jmp0, HoonMap.get_put]
  rw [hg]
  show (blockStep O scry blkG [] st (SkaModel.regsOf vals) t (jmp0 0)).bind _ = _
  have hb : blockStep O scry blkG [] st (SkaModel.regsOf vals) t (jmp0 0) =
      (O.call st bG false [] t scry).map Sum.inl := by
    simp [blockStep, blkG, evalPass, evalPassLoop, runOps, finStep, jmp0]
  rw [hb]
  cases O.call st bG false [] t scry <;> rfl

/-- **The code satisfies (FIN)**: under an oracle that answers the calls as Nock does, it does what Nock does. -/
theorem fin_selfcall : Fin envG codeG bG nmG strG := by
  intro σ O st trace subj vals fuel hO _ _ hsome _
  rw [execEntry_G]
  cases fuel with
  | zero => cases hsome
  | succ n =>
    have hn : nommF libT (A 0) codeG (n + 1) trace subj nmG = some (Tone.zero (A 1)) := rfl
    rw [hn]
    exact (hO.1 st bG nmG subj [] trace (A 0) (Tone.zero (A 1)) (n + 1) (by simp [codeG])
      (by simp [envG, split]) hn).1.1

/-- **The program made of the code returns at no depth.** -/
theorem prog_selfcall (nk : Noun → Noun → Noun → Option Tone) :
    ∀ (d : Nat) (st : Unit) (vals : List Noun) (t : Trace) (scry : Noun),
      execEntry libT (progO progG nk d) st strG vals t scry = Option.none
  | 0, st, vals, t, scry => by rw [execEntry_G]; rfl
  | d + 1, st, vals, t, scry => by
    rw [execEntry_G, progO_call]
    have hp : progG.pick bG false = some strG := by simp [Prog.pick, progG]
    rw [hp]
    exact prog_selfcall nk d st [] t scry

/-- **Witness 2, whole**: a table that satisfies `CodeOK`, a code of its one bell that satisfies `Fin`, a subject
on which the reference returns, and the program made of the code returning at no depth on it. -/
theorem fin_not_prog :
    CodeOK libT codeG ∧ Fin envG codeG bG nmG strG ∧ progG.nary bG = some strG ∧
    nommF libT (A 0) codeG 1 [] (A 0) nmG = some (Tone.zero (A 1)) ∧
    ∀ (nk : Noun → Noun → Noun → Option Tone) (d : Nat),
      execEntry libT (progO progG nk d) () strG [] [] (A 0) = Option.none :=
  ⟨codeOK_G, fin_selfcall, by simp [progG], rfl, fun nk d => prog_selfcall nk d () [] [] (A 0)⟩

end Formalization.SkaModel.RunSpec.Gap
