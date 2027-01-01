import proofs.Link.Support.SecondFactBase
import proofs.Link.Restated.Regs
import proofs.Link.Molds.Jmp

/-!
# The mold `$%(pole termin)`: the sample of `+get-regs`

`op=$%(pole termin)` (Hoon line 3436 of `desk/lib/nock-compilation.hoon`).  The model's type is `Pole ⊕ Termin`
with the encoder `opNoun` (also used by `getRegs`, `proofs/Link/Restated/Regs.lean`).  The two encoders of the
parts, `Pole.toNoun` and `Termin.toNoun` (`proofs/Sound/Interpreter/Types.lean`), are NOT recursive: a script names their
equations by constructor (below), never their definitions; `opNoun` by its two
`@[simp]` equations `opNoun_pole`, `opNoun_fin`.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-! ## The encoders by constructor -/

theorem Pole.toNoun_imm (n : Noun) (d : Nat) : (Pole.imm n d).toNoun = C (A Tag.imm) (C n (A d)) := rfl
theorem Pole.toNoun_mov (s d : Nat) : (Pole.mov s d).toNoun = C (A Tag.mov) (C (A s) (A d)) := rfl
theorem Pole.toNoun_inc (s d : Nat) : (Pole.inc s d).toNoun = C (A Tag.inc) (C (A s) (A d)) := rfl
theorem Pole.toNoun_con (h t d : Nat) : (Pole.con h t d).toNoun = C (A Tag.con) (C (A h) (C (A t) (A d))) := rfl
theorem Pole.toNoun_hed (s d : Nat) : (Pole.hed s d).toNoun = C (A Tag.hed) (C (A s) (A d)) := rfl
theorem Pole.toNoun_tal (s d : Nat) : (Pole.tal s d).toNoun = C (A Tag.tal) (C (A s) (A d)) := rfl
theorem Pole.toNoun_cel (p : Nat) : (Pole.cel p).toNoun = C (A Tag.cel) (A p) := rfl
theorem Pole.toNoun_lob (p : Nat) : (Pole.lob p).toNoun = C (A Tag.lob) (A p) := rfl
theorem Pole.toNoun_equ (l r : Nat) : (Pole.equ l r).toNoun = C (A Tag.equ) (C (A l) (A r)) := rfl
theorem Pole.toNoun_hsp (n : Nat) (f : Noun) : (Pole.hsp n f).toNoun = C (A Tag.hsp) (C (A n) f) := rfl
theorem Pole.toNoun_hse (n : Nat) (f : Noun) : (Pole.hse n f).toNoun = C (A Tag.hse) (C (A n) f) := rfl
theorem Pole.toNoun_hdp (n : Nat) (p : Nat) (f : Noun) : (Pole.hdp n p f).toNoun = C (A Tag.hdp) (C (A n) (C (A p) f)) := rfl
theorem Pole.toNoun_hde (n : Nat) (p : Nat) (f : Noun) : (Pole.hde n p f).toNoun = C (A Tag.hde) (C (A n) (C (A p) f)) := rfl
theorem Pole.toNoun_hmp (a : Bell) (v : List Nat) (f : Noun) : (Pole.hmp a v f).toNoun = C (A Tag.hmp) (C a.toNoun (C (listNoun A v) f)) := rfl
theorem Pole.toNoun_htp (n : TraceTag) (p : Nat) (f : Noun) : (Pole.htp n p f).toNoun = C (A Tag.htp) (C (A n.toNat) (C (A p) f)) := rfl
theorem Pole.toNoun_hcp (n : Noun) (f : Noun) : (Pole.hcp n f).toNoun = C (A Tag.hcp) (C n f) := rfl
theorem Pole.toNoun_hte : Pole.hte.toNoun = C (A Tag.hte) (A 0) := rfl
theorem Pole.toNoun_spy (e p d : Nat) : (Pole.spy e p d).toNoun = C (A Tag.spy) (C (A e) (C (A p) (A d))) := rfl
theorem Pole.toNoun_nok (u f d : Nat) : (Pole.nok u f d).toNoun = C (A Tag.nok) (C (A u) (C (A f) (A d))) := rfl
theorem Pole.toNoun_cal (a : Bell) (v : List Nat) (d : Nat) : (Pole.cal a v d).toNoun = C (A Tag.cal) (C a.toNoun (C (listNoun A v) (A d))) := rfl
theorem Pole.toNoun_caf (a : Bell) (v : List Nat) (d : Nat) (n : Ring) : (Pole.caf a v d n).toNoun = C (A Tag.caf) (C a.toNoun (C (listNoun A v) (C (A d) n.toNoun))) := rfl
theorem Pole.toNoun_cam (a : Bell) (v : List Nat) (d : Nat) (k : Noun) : (Pole.cam a v d k).toNoun = C (A Tag.cam) (C a.toNoun (C (listNoun A v) (C (A d) k))) := rfl
theorem Pole.toNoun_csl (a : Bell) (s d : Nat) : (Pole.csl a s d).toNoun = C (A Tag.csl) (C a.toNoun (C (A s) (A d))) := rfl
theorem Pole.toNoun_csf (a : Bell) (s d : Nat) (n : Ring) : (Pole.csf a s d n).toNoun = C (A Tag.csf) (C a.toNoun (C (A s) (C (A d) n.toNoun))) := rfl
theorem Pole.toNoun_csm (a : Bell) (s d : Nat) (k : Noun) : (Pole.csm a s d k).toNoun = C (A Tag.csm) (C a.toNoun (C (A s) (C (A d) k))) := rfl
theorem Pole.toNoun_rtl (i d : Nat) : (Pole.rtl i d).toNoun = C (A Tag.rtl) (C (A i) (A d)) := rfl
theorem Termin.toNoun_clq (s : Nat) (z o : Jmp) : (Termin.clq s z o).toNoun = C (A Tag.clq) (C (A s) (C z.toNoun o.toNoun)) := rfl
theorem Termin.toNoun_eqq (l r : Nat) (z o : Jmp) : (Termin.eqq l r z o).toNoun = C (A Tag.eqq) (C (A l) (C (A r) (C z.toNoun o.toNoun))) := rfl
theorem Termin.toNoun_brn (s : Nat) (z o : Jmp) : (Termin.brn s z o).toNoun = C (A Tag.brn) (C (A s) (C z.toNoun o.toNoun)) := rfl
theorem Termin.toNoun_brz (s : Nat) (z o : Jmp) : (Termin.brz s z o).toNoun = C (A Tag.brz) (C (A s) (C z.toNoun o.toNoun)) := rfl
theorem Termin.toNoun_hop (t : Jmp) : (Termin.hop t).toNoun = C (A Tag.hop) t.toNoun := rfl
theorem Termin.toNoun_jmp (a : Bell) (v : List Nat) : (Termin.jmp a v).toNoun = C (A Tag.jmp) (C a.toNoun (listNoun A v)) := rfl
theorem Termin.toNoun_jmf (a : Bell) (v : List Nat) (n : Ring) : (Termin.jmf a v n).toNoun = C (A Tag.jmf) (C a.toNoun (C (listNoun A v) n.toNoun)) := rfl
theorem Termin.toNoun_jsp (a : Bell) (s : Nat) : (Termin.jsp a s).toNoun = C (A Tag.jsp) (C a.toNoun (A s)) := rfl
theorem Termin.toNoun_jsf (a : Bell) (s : Nat) (n : Ring) : (Termin.jsf a s n).toNoun = C (A Tag.jsf) (C a.toNoun (C (A s) n.toNoun)) := rfl
theorem Termin.toNoun_don (s : Nat) : (Termin.don s).toNoun = C (A Tag.don) (A s) := rfl
theorem Termin.toNoun_dox (v : List Nat) (n : Rets) : (Termin.dox v n).toNoun = C (A Tag.dox) (C (listNoun A v) n.toNoun) := rfl
theorem Termin.toNoun_bom (o : Option Nat) : (Termin.bom o).toNoun = C (A Tag.bom) (unitNoun A o) := rfl
theorem Termin.toNoun_lti (n : Nat) (s : Nat) (z o : Jmp) : (Termin.lti n s z o).toNoun = C (A Tag.lti) (C (A n) (C (A s) (C z.toNoun o.toNoun))) := rfl

/-- The noun of an op or a terminator is a cell. -/
theorem opNoun_wut (o : Pole ⊕ Termin) : wut (opNoun o) = A 0 := by
  rcases o with p | t
  · cases p <;> rfl
  · cases t <;> rfl

/-! ## `+get-regs` as the Nock of the pill answers on a `termin-out`

The header mold `termin` has no `%lti` (it is of `termin-out`): the `?-` of the arm does not test for it and falls
into its last case, `%bom`, whose list is `~`.  `finRegsH` is the restated function's `finRegs` with that answer at
`%lti`; the link of the arm is stated on `getRegsH`, and `getRegsH_eq` gives the restated function `getRegs` where the
op is no `%lti` (for the blocks of a straight: `Opt.NoLti`, `proofs/Sound/Optimizer/OptAliasLti.lean`).  The shape is
that of `getJmpsH`. -/

/-- `+get-regs` of a terminator, as the Nock answers: `~` at `%lti`. -/
def finRegsH : Termin → List Nat
  | Termin.lti _ _ _ _ => []
  | t => Opt.finRegs t

/-- `+get-regs` (Hoon line 3435) on the sum, as the Nock answers. -/
def getRegsH : Pole ⊕ Termin → List Nat
  | Sum.inl p => Opt.poleRegs p
  | Sum.inr t => finRegsH t

theorem finRegsH_eq (t : Termin) (h : ∀ n s z o, t ≠ Termin.lti n s z o) : finRegsH t = Opt.finRegs t := by
  cases t <;> first | rfl | exact absurd rfl (h _ _ _ _)

/-- **The restated function where the op is no `%lti`**: the caller of the arm gives the condition. -/
theorem getRegsH_eq (op : Pole ⊕ Termin) (h : ∀ n s z o, op ≠ Sum.inr (Termin.lti n s z o)) :
    getRegsH op = getRegs op := by
  rcases op with p | t
  · rfl
  · exact finRegsH_eq t (fun n s z o e => h n s z o (by rw [e]))

end Link
end Formalization
