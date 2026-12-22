import lemmas.Fin.FinProgDef

/-- (LIB) this file is a counterexample by evaluation (`decide`): it stands at the library of the rows. -/
local instance libRowAt : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩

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
the oracle by the fuel of the run (`OracleAt`, `FinAt`).

**Run seven** (sections 3 and 4 of the file).  The pair that the tops take of the oracle since run seven,
`OracleAt` with `OracleSame`, HAS a model on the table of witness 1 (`oracleAt_same_model`): the oracle that
answers every call of the bell as the reference does on the subject rebuilt to the data of the sock.  **Witness
3** (`not_same_was`): with `sameOn` as it was until run seven (at `%both` it compared the halves by the two needs
and not the whole noun, which is a register of the need) the pair had NO model on the table of the bell
`[dunno] [[0 2] [0 1]]`, whose need by the model of `member` is `[%both %this %none]` (executed,
`fin/prog/W2.lean`): the reference tells `[1 2]` from `[1 3]`.  `sameOn` at `%both` is equality since run seven
(`lemmas/Run/Run.lean`), and with it the pair has a model on that table too (`oracleAt_same_model_both`). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec.Gap

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Witness 1 -/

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

/-! ## 2. Witness 2 -/

/-- The bell `[1 1]` under the sock that knows nothing. -/
def bG : Bell := ⟨Sock.dunno, C (A 1) (A 1)⟩
def nmG : Nomm := Nomm.n1 (A 1)
def codeG : Bell → Option Nomm := fun b => if b = bG then some nmG else Option.none
/-- One block: a tail call of the bell itself, by arguments, with no argument. -/
def blkG : Blob := ⟨[], [], Termin.jmp bG []⟩
def strG : Straight TM := ⟨NeedOrd.none, 0, HoonMap.put HoonMap.empty 0 blkG⟩
def envG : CallEnv :=
  ⟨fun b => if b = bG then some NeedOrd.none else Option.none, fun _ => NeedOrd.none, fun _ => false,
   fun _ => Option.none, fun _ => some false, fun _ _ _ _ _ => false, fun _ => Option.none⟩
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

/-! ## 3. `OracleAt` with `OracleSame` has a model on the table of witness 1 -/

/-- The reference of the indirect call, at the fuel where it returns. -/
noncomputable def nokRef (u f : Noun) : Option Tone :=
  open Classical in
  if h : ∃ r, ∃ m, minkF libT (A 0) m [] u f = some r then some (Classical.choose h) else Option.none

theorem nokRef_eq {u f : Noun} {m : Nat} {r : Tone} (h : minkF libT (A 0) m [] u f = some r) :
    nokRef u f = some r := by
  have hex : ∃ r, ∃ m, minkF libT (A 0) m [] u f = some r := ⟨r, m, h⟩
  unfold nokRef
  rw [dif_pos hex]
  obtain ⟨m', hm'⟩ := Classical.choose_spec hex
  exact congrArg some (minkF_det libT (A 0) hm' h)

/-- **The oracle of the table of `bW`**: every call of the bell answers 6, which is what the reference gives on
the subject rebuilt to the data of the sock, `[5 0]`, and on every subject that fits; the indirect call is the
reference. -/
noncomputable def oW : Oracle σ :=
  ⟨fun st b _ _ _ _ => if b = bW then some (Tone.zero (A 6), st) else Option.none,
   fun st u f _ => (nokRef u f).map fun r => (r, st)⟩

/-- On a subject that fits the bell the reference gives 6 when it returns. -/
theorem nommW_val {x : Noun} (hx : SkaModel.Fits bW.less x) {m : Nat} {t : Trace} {r : Tone}
    (hr : nommF libT (A 0) codeW m t x nmW = some r) : r = Tone.zero (A 6) := by
  have hx' : FitsCape (Cape.cell Cape.yes Cape.no) (C (A 5) (A 0)) x := hx
  unfold FitsCape at hx'
  rcases hx' with h | ⟨dh, dt, nh, nt, hd, hn, hh, _⟩
  · cases h
  · subst hn
    have e : dh = A 5 := by cases hd; rfl
    subst e
    have e2 : nh = A 5 := hh
    subst e2
    cases m with
    | zero => cases hr
    | succ m =>
      cases m with
      | zero => cases hr
      | succ m =>
        have : nommF libT (A 0) codeW (m + 2) t (C (A 5) nt) nmW = some (Tone.zero (A 6)) := rfl
        rw [this] at hr
        exact (Option.some.inj hr).symm

theorem oracleAt_W (n k : Nat) : OracleAt (oW : Oracle σ) codeW needW n k where
  args := fun st b nm x vals t r m _ hb hx _ hr => by
    by_cases e : b = bW
    · subst e
      have e2 : nmW = nm := by simpa [codeW] using hb
      subst e2
      rw [nommW_val hx hr]
      exact ⟨by simp [oW], by simp [oW]⟩
    · simp [codeW, e] at hb
  subj := fun st b nm x t r m _ hb hx hr => by
    by_cases e : b = bW
    · subst e
      have e2 : nmW = nm := by simpa [codeW] using hb
      subst e2
      rw [nommW_val hx hr]
      exact ⟨by simp [oW], by simp [oW]⟩
    · simp [codeW, e] at hb
  soft := fun st b nm nd x y t r m _ hb _ hx _ hr => by
    by_cases e : b = bW
    · subst e
      have e2 : nmW = nm := by simpa [codeW] using hb
      subst e2
      rw [nommW_val hx hr]
      exact ⟨by simp [oW], by simp [oW]⟩
    · simp [codeW, e] at hb
  nok := fun st u f r m _ hm => by
    show (nokRef u f).map (fun r => (r, st)) = some (r, st)
    rw [nokRef_eq hm]; rfl
  trace := fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

theorem oracleSame_W : OracleSame (oW : Oracle σ) needW :=
  fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩

/-- **The pair that the tops take of the oracle is not empty on the table of witness 1**: an oracle that is
`OracleAt` at every fuel and every slack, and `OracleSame`. -/
theorem oracleAt_same_model :
    ∃ O : Oracle σ, (∀ n k, OracleAt O codeW needW n k) ∧ OracleSame O needW :=
  ⟨oW, oracleAt_W, oracleSame_W⟩

/-! ## 4. Witness 3: `sameOn` at `%both` -/

/-- `sameOn` as it was until run seven: at `%both` the halves by the two needs, not the whole noun. -/
def sameOnWas : NeedOrd → Noun → Noun → Bool
  | NeedOrd.none, _, _ => true
  | NeedOrd.this, x, y => x == y
  | NeedOrd.pair p q, Noun.cell a b, Noun.cell c d => sameOnWas p a c && sameOnWas q b d
  | NeedOrd.both p q, Noun.cell a b, Noun.cell c d => sameOnWas p a c && sameOnWas q b d
  | _, x, y => x == y

/-- The bell `[[0 2] [0 1]]` under the sock that knows nothing: the head of the subject and the subject whole. -/
def bB : Bell := ⟨Sock.dunno, C (C (A 0) (A 2)) (C (A 0) (A 1))⟩
def nmB : Nomm := Nomm.cons (Nomm.n0 2) (Nomm.n0 1)
def codeB : Bell → Option Nomm := fun b => if b = bB then some nmB else Option.none
/-- The need that the model of `member` gives the bell (`memberDone`, executed): the whole and the head. -/
def needB : Bell → Option NeedOrd :=
  fun b => if b = bB then some (NeedOrd.both NeedOrd.this NeedOrd.none) else Option.none

/-- **With `sameOn` as it was, no oracle is `OracleAt` and blind on the table of `bB`**: `[1 2]` and `[1 3]` have
the same head, and the reference gives `[1 1 2]` and `[1 1 3]`. -/
theorem not_same_was (O : Oracle σ) (st : σ) :
    ¬ (OracleAt O codeB needB 3 0 ∧
      ∀ st b nd x y t gul, needB b = some nd → sameOnWas nd x y = true →
        sameAnswer (O.call st b true [x] t gul) (O.call st b true [y] t gul)) := by
  intro ⟨hA, hS⟩
  have hf : ∀ x, SkaModel.Fits bB.less x := fun _ => trivial
  have h1 := hA.subj st bB nmB (C (A 1) (A 2)) [] (Tone.zero (C (A 1) (C (A 1) (A 2)))) 2 (by omega)
    (by simp [codeB]) (hf _) (by decide)
  have h2 := hA.subj st bB nmB (C (A 1) (A 3)) [] (Tone.zero (C (A 1) (C (A 1) (A 3)))) 2 (by omega)
    (by simp [codeB]) (hf _) (by decide)
  have h3 := hS st bB (NeedOrd.both NeedOrd.this NeedOrd.none) (C (A 1) (A 2)) (C (A 1) (A 3)) [] (A 0)
    (by simp [needB]) (by decide)
  have := (sameAnswer_trans (sameAnswer_symm h1) (sameAnswer_trans h3 h2)).1
  simp [blur] at this

/-- The oracle of the table of `bB`: the reference on the first argument, which is the subject whole by subject
and by arguments (the whole of a `%both` is the first part of the split). -/
noncomputable def oB : Oracle σ :=
  ⟨fun st b _ vals t _ => if b = bB then
      (match vals with
        | x :: _ => (nommF libT (A 0) codeB 2 t x nmB).map fun r => (r, st)
        | [] => Option.none)
    else Option.none,
   fun st u f _ => (nokRef u f).map fun r => (r, st)⟩

theorem nommB_cell (t : Trace) (a c : Noun) :
    nommF libT (A 0) codeB 2 t (C a c) nmB = some (Tone.zero (C a (C a c))) := by
  have s2 : slot? 2 (Noun.cell a c) = some a := by rw [zslot_two]; rfl
  show tbind (nommStep libT (A 0) codeB (nommF libT (A 0) codeB 0) (minkF libT (A 0) 0) t (C a c) (Nomm.n0 2))
    (fun x => tbind (nommStep libT (A 0) codeB (nommF libT (A 0) codeB 0) (minkF libT (A 0) 0) t (C a c)
      (Nomm.n0 1)) fun y => some (Tone.zero (C x y))) = _
  simp [nommStep, s2, tbind, C]

theorem nommB_atom (t : Trace) (a : Nat) :
    nommF libT (A 0) codeB 2 t (Noun.atom a) nmB = some (Tone.two t) := by
  have s2 : slot? 2 (Noun.atom a) = Option.none := by rw [zslot_two]; rfl
  show tbind (nommStep libT (A 0) codeB (nommF libT (A 0) codeB 0) (minkF libT (A 0) 0) t (Noun.atom a)
    (Nomm.n0 2)) (fun x => tbind (nommStep libT (A 0) codeB (nommF libT (A 0) codeB 0) (minkF libT (A 0) 0) t
      (Noun.atom a) (Nomm.n0 1)) fun y => some (Tone.zero (C x y))) = _
  simp [nommStep, s2, tbind]

theorem nommB_two (t : Trace) (x : Noun) : ∃ r, nommF libT (A 0) codeB 2 t x nmB = some r := by
  cases x with
  | atom a => exact ⟨_, nommB_atom t a⟩
  | cell a c => exact ⟨_, nommB_cell t a c⟩

theorem nommB_val {x : Noun} {m : Nat} {t : Trace} {r : Tone}
    (hr : nommF libT (A 0) codeB m t x nmB = some r) : nommF libT (A 0) codeB 2 t x nmB = some r := by
  obtain ⟨r2, h2⟩ := nommB_two t x
  have h1 := nommF_le libT (A 0) codeB (Nat.le_max_left 2 m) t x nmB r2 h2
  have h3 := nommF_le libT (A 0) codeB (Nat.le_max_right 2 m) t x nmB r hr
  rw [h1] at h3
  cases h3
  exact h2

theorem oB_call (st : σ) (m : Bool) (x : Noun) (l : List Noun) (t : Trace) (gul : Noun) :
    (oB : Oracle σ).call st bB m (x :: l) t gul = (nommF libT (A 0) codeB 2 t x nmB).map fun r => (r, st) := by
  simp [oB]

theorem oracleAt_B (n k : Nat) : OracleAt (oB : Oracle σ) codeB needB n k where
  args := fun st b nm x vals t r m _ hb _ hv hr => by
    by_cases e : b = bB
    · subst e
      have e2 : nmB = nm := by simpa [codeB] using hb
      subst e2
      cases x with
      | atom a => simp [needB, split] at hv
      | cell h tl =>
        have hv' : vals = C h tl :: [h] := by simpa [needB, split] using hv.symm
        subst hv'
        rw [oB_call, nommB_val hr]
        exact ⟨rfl, rfl⟩
    · simp [codeB, e] at hb
  subj := fun st b nm x t r m _ hb _ hr => by
    by_cases e : b = bB
    · subst e
      have e2 : nmB = nm := by simpa [codeB] using hb
      subst e2
      rw [oB_call, nommB_val hr]
      exact ⟨rfl, rfl⟩
    · simp [codeB, e] at hb
  soft := fun st b nm nd x y t r m _ hb hn _ hxy hr => by
    by_cases e : b = bB
    · subst e
      have e2 : nmB = nm := by simpa [codeB] using hb
      subst e2
      have e3 : NeedOrd.both NeedOrd.this NeedOrd.none = nd := by simpa [needB] using hn
      subst e3
      have e4 : y = x := hxy
      subst e4
      rw [oB_call, nommB_val hr]
      exact ⟨rfl, rfl⟩
    · simp [codeB, e] at hb
  nok := fun st u f r m _ hm => by
    show (nokRef u f).map (fun r => (r, st)) = some (r, st)
    rw [nokRef_eq hm]; rfl
  trace := fun st b m vals t t' gul ht => by
    by_cases e : b = bB
    · subst e
      cases vals with
      | nil => exact ⟨rfl, rfl⟩
      | cons x l =>
        rw [oB_call, oB_call]
        cases x with
        | cell a c =>
          have e1 := nommB_cell t a c
          have e2 := nommB_cell t' a c
          rw [show Noun.cell a c = C a c from rfl, e1, e2]
          exact ⟨rfl, rfl⟩
        | atom a =>
          rw [nommB_atom, nommB_atom]
          refine ⟨?_, rfl⟩
          show some (Tone.two (t.map blurFrame)) = some (Tone.two (t'.map blurFrame))
          rw [ht]
    · have h : ∀ tr, (oB : Oracle σ).call st b m vals tr gul = Option.none := fun tr => by simp [oB, e]
      rw [h, h]
      exact ⟨rfl, rfl⟩

theorem oracleSame_B : OracleSame (oB : Oracle σ) needB := by
  intro st b nd x y t gul hn hs
  by_cases e : b = bB
  · subst e
    have e3 : NeedOrd.both NeedOrd.this NeedOrd.none = nd := by simpa [needB] using hn
    subst e3
    have e4 : x = y := by simpa [sameOn] using hs
    subst e4
    exact ⟨rfl, rfl⟩
  · simp [needB, e] at hn

/-- **With `sameOn` as it is since run seven the pair has a model on the table of `bB`.** -/
theorem oracleAt_same_model_both :
    ∃ O : Oracle σ, (∀ n k, OracleAt O codeB needB n k) ∧ OracleSame O needB :=
  ⟨oB, oracleAt_B, oracleSame_B⟩

end Formalization.SkaModel.RunSpec.Gap
