import lemmas.Bwd.BwdProg
import lemmas.Bwd.BwdFol
import lemmas.Fin.FinInline
import lemmas.Fin.FinQRet
import lemmas.Fin.FinQRetTab

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part sixteen: the recursion from `CodeOKS` (track BWD, run one, 2026-12-22)

After the Hoon round of `+safe-fol-fol` the two premises `CodeOK` and `FolOK` of the recursion are ONE fact of the
analysis, track FIN's `CodeOKS` (`lemmas/Fin/FinAnnotS.lean`: `Annot` with "a `+safe-fol-fol` formula part of a
direct call returns a product on every subject of the call"; `CodeOKS.folOK`, `lemmas/Fin/FinInline.lean`).  On the
Hoon before the round `FolOK` was false at a reached table (FIN's witness; section 2.7 of the report has it on the
real compiler), so `prog_bwd` was a statement about no real table; from here it is about the tables that meet
`CodeOKS`.

* `prog_bwdS`, `prog_bwdS_args_mink`, `prog_bwdS_subj_mink`: `prog_bwd` and its two `ContractBwd`-shaped
  corollaries with `CodeOKS libT code` in the place of `CodeOK` and `FolOK`.
* `BwdHyps code P nk`: the hypotheses of the recursion that are LEFT once `CodeOKS` is discharged, as one
  structure, so that the statements at the tables are short.
* **`prog_bwd_reachI`**, **`prog_bwd_tabX`**: the recursion at the tables of the pokes, where `CodeOKS` is track
  FIN's theorem (`QRet.codeOKS_reachI`: every state that the pokes of the top statement reach from the empty
  state, at the totality track's instance `armsI`, no hypothesis; `QRet.codeOKS_tabX`: the table of the driver read
  off a state with `InvK`).  The hypothesis is DISCHARGED there, not carried.
* `sffAxes_of_sffOn`, `sff_retF_on`: the pointwise lemma of `BwdFol.lean` under track FIN's hypothesis `SffOn P q`
  (`lemmas/Fin/FinQRet.lean`): a formula part that `+safe-fol-fol` accepts returns a product IN THE REFERENCE
  `nommF` on every subject of `P`.  It is the twin of `QRet.annot_sff_returns` (the same on the formula, in
  `Mink`, under `Annot`) and needs no `Annot`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

section Knot

variable {code : Bell → Option Nomm} {P : Prog} {nk : Noun → Noun → Noun → Option Tone}

/-- **The recursion of (BWD) from `CodeOKS`.** -/
theorem prog_bwdS (hS : Drv.CodeOKS libT code) (hdet : NeedDet (gul := gul) code P.need) (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, minkF libT gul m [] u f = some r → nk u f gul = some r)
    (hAB : ∀ b nm str, code b = some nm → P.nary b = some str → FinBwd (gul := gul) P.need code b nm str)
    (hMB : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoBwd (gul := gul) P.need code nm str)
    (hdetT : NeedDetT (gul := gul) code P.need)
    (hnkB : ∀ u f r, nk u f gul = some r → ∃ m, minkF libT gul m [] u f = some r) :
    ∀ d, OracleBwd (gul := gul) (progO P nk d) code P.need :=
  prog_bwd (gul := gul) hS.toCodeOK hS.folOK hdet hcl hA hM hnk hAB hMB hdetT hnkB

/-- The corollary by arguments, from `CodeOKS`. -/
theorem prog_bwdS_args_mink (hS : Drv.CodeOKS libT code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, minkF libT gul m [] u f = some r → nk u f gul = some r)
    (hAB : ∀ b nm str, code b = some nm → P.nary b = some str → FinBwd (gul := gul) P.need code b nm str)
    (hMB : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoBwd (gul := gul) P.need code nm str)
    (hdetT : NeedDetT (gul := gul) code P.need)
    (hnkB : ∀ u f r, nk u f gul = some r → ∃ m, minkF libT gul m [] u f = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {vals : List Noun} {t : Trace} {a : Tone × Unit}
    {d : Nat} (hb : code b = some nm) (hs : P.nary b = some str) (hx : SkaModel.Fits b.less x)
    (hv : split str.need x = some vals)
    (h : execEntry libT (progO P nk d) () str vals t gul = some a) :
    ∃ r, Mink libT gul t x b.fol r ∧ blur (some a.1) = blur (some r) :=
  prog_bwd_args_mink (gul := gul) hS.toCodeOK hS.folOK hdet hcl hA hM hnk hAB hMB hdetT hnkB hb hs hx hv h

/-- The corollary by subject, from `CodeOKS`. -/
theorem prog_bwdS_subj_mink (hS : Drv.CodeOKS libT code) (hdet : NeedDet (gul := gul) code P.need)
    (hcl : P.Closed)
    (hA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str)
    (hM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str)
    (hnk : ∀ u f r m, minkF libT gul m [] u f = some r → nk u f gul = some r)
    (hAB : ∀ b nm str, code b = some nm → P.nary b = some str → FinBwd (gul := gul) P.need code b nm str)
    (hMB : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoBwd (gul := gul) P.need code nm str)
    (hdetT : NeedDetT (gul := gul) code P.need)
    (hnkB : ∀ u f r, nk u f gul = some r → ∃ m, minkF libT gul m [] u f = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {a : Tone × Unit}
    {d : Nat} (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (h : execEntry libT (progO P nk d) () str [x] t gul = some a) :
    ∃ r, Mink libT gul t x b.fol r ∧ blur (some a.1) = blur (some r) :=
  prog_bwd_subj_mink (gul := gul) hS.toCodeOK hS.folOK hdet hcl hA hM hnk hAB hMB hdetT hnkB hb hs hx h

/-- **The hypotheses of the recursion of (BWD) that are left once `CodeOKS` is discharged**: the forward laws of
the program's straights (`finA`, `finM`: (FIN), track FIN), the forward `NeedDet` and the forward clause of the
indirect-call answer (`nkF`), which the forward recursion `prog_oracle` takes too; and the four of the converse:
(BWD) of every straight (`bwdA`, `bwdM`), `NeedDetT`, the backward clause of the indirect-call answer (`nkB`). -/
structure BwdHyps (code : Bell → Option Nomm) (P : Prog) (nk : Noun → Noun → Noun → Option Tone) (gul : Noun := A 0) : Prop where
  det : NeedDet (gul := gul) code P.need
  closed : P.Closed
  finA : ∀ b nm str, code b = some nm → P.nary b = some str → FinAt (gul := gul) P.need code b nm str
  finM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoAt (gul := gul) P.need code nm str
  nkF : ∀ u f r m, minkF libT gul m [] u f = some r → nk u f gul = some r
  bwdA : ∀ b nm str, code b = some nm → P.nary b = some str → FinBwd (gul := gul) P.need code b nm str
  bwdM : ∀ b nm str, code b = some nm → P.mono b = some str → FinMonoBwd (gul := gul) P.need code nm str
  detT : NeedDetT (gul := gul) code P.need
  nkB : ∀ u f r, nk u f gul = some r → ∃ m, minkF libT gul m [] u f = some r

/-- The recursion from `CodeOKS` and the hypotheses left. -/
theorem BwdHyps.oracle (hS : Drv.CodeOKS libT code) (H : BwdHyps (gul := gul) code P nk) :
    ∀ d, OracleBwd (gul := gul) (progO P nk d) code P.need :=
  prog_bwdS (gul := gul) hS H.det H.closed H.finA H.finM H.nkF H.bwdA H.bwdM H.detT H.nkB

end Knot

/-! ## At the tables of the pokes: `CodeOKS` is discharged -/

section Tables

open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt Formalization.SkaModel.Total

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The recursion of (BWD) at every state that the pokes of the top statement reach** (`%full` and `%fast` from
outside, `+eval-top`, `+eval-mook`, from the empty state, at the totality track's instance `armsI`): `CodeOK` and
`FolOK` are no hypotheses, by track FIN's `QRet.codeOKS_reachI`. -/
theorem prog_bwd_reachI (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) (lib0 : Lib) (hot : H)
    {st : CSt M TM (JX M Total.Regs) H (CRX M)}
    (h : ReachI lib0 (pokeSF (armsI A0 env fold frozen) opt) (emptyN hot) st)
    {P : Prog} {nk : Noun → Noun → Noun → Option Tone} (Hy : BwdHyps (gul := gul) (realOf st.long.code) P nk) :
    ∀ d, OracleBwd (gul := gul) (progO P nk d) (realOf st.long.code) P.need :=
  Hy.oracle (QRet.codeOKS_reachI A0 env fold frozen opt lib0 libT hot h)

/-- **The recursion of (BWD) at the table of the driver read off a state with `InvK`** (track FIN's invariant of
the scan's state, which every poke keeps: `QRet.invK_pokeSF`). -/
theorem prog_bwd_tabX {L : LongB M} (hK : QRet.InvK libT L) (fS : SccFuel M) (j : JX M R)
    (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit) (inl : M Bell Nomm)
    {P : Prog} {nk : Noun → Noun → Noun → Option Tone} (Hy : BwdHyps (gul := gul) (tabX fS L j sccs scc inl).code P nk) :
    ∀ d, OracleBwd (gul := gul) (progO P nk d) (tabX fS L j sccs scc inl).code P.need :=
  Hy.oracle (QRet.codeOKS_tabX hK fS j sccs scc inl)

end Tables

/-- Track FIN's `SffOn P q` gives the axes of `sffAxes q` in every subject of `P`. -/
theorem sffAxes_of_sffOn {P : Noun → Prop} {x : Noun} (hx : P x) :
    ∀ (q : Nomm), QRet.SffOn P q → ∀ a ∈ sffAxes q, ∃ v, slot? a x = some v := by
  intro q
  induction q with
  | n0 a =>
    intro h b hb
    simp only [sffAxes, List.mem_singleton] at hb
    subst hb
    exact h x hx
  | cons p q ihp ihq =>
    intro h a ha
    simp only [sffAxes, List.mem_append] at ha
    exact ha.elim (ihp h.1 a) (ihq h.2 a)
  | n11s tag q f ih => intro h a ha; exact ih h a (by simpa only [sffAxes] using ha)
  | n11d tag c q f _ ihq => intro h a ha; exact ihq h a (by simpa only [sffAxes] using ha)
  | mean p b q f k _ ihq => intro h a ha; exact ihq h a (by simpa only [sffAxes] using ha)
  | n1 _ => intro _ a ha; simp [sffAxes] at ha
  | n2 _ _ _ => intro _ a ha; simp [sffAxes] at ha
  | n3 _ => intro _ a ha; simp [sffAxes] at ha
  | n4 _ => intro _ a ha; simp [sffAxes] at ha
  | n5 _ _ => intro _ a ha; simp [sffAxes] at ha
  | n6 _ _ _ => intro _ a ha; simp [sffAxes] at ha
  | n7 _ _ => intro _ a ha; simp [sffAxes] at ha
  | n10 _ _ _ => intro _ a ha; simp [sffAxes] at ha
  | n12 _ _ => intro _ a ha; simp [sffAxes] at ha

/-- **A formula part that `+safe-fol-fol` accepts returns a product in the reference on every subject of `P`**,
when `P` has the axes it fetches (`SffOn`, what the analysis knows at a direct call). -/
theorem sff_retF_on (code : Bell → Option Nomm) (gul : Noun) {P : Noun → Prop} {q : Nomm}
    (h : safeFolFol q = true) (ho : QRet.SffOn P q) {x : Noun} (hx : P x) (t : Trace) :
    ∃ m v, nommF libT gul code m t x q = some (Tone.zero v) :=
  sff_retF code gul h (sffAxes_of_sffOn hx q ho) t

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms prog_bwdS
open Formalization.SkaModel.RunSpec in
#print axioms prog_bwdS_args_mink
open Formalization.SkaModel.RunSpec in
#print axioms prog_bwdS_subj_mink
open Formalization.SkaModel.RunSpec in
#print axioms sff_retF_on
open Formalization.SkaModel.RunSpec in
#print axioms prog_bwd_reachI
open Formalization.SkaModel.RunSpec in
#print axioms prog_bwd_tabX
