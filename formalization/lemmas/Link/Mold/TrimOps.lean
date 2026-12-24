import lemmas.Link.Mold.TrimLink

/-!
# The twin of `+trim-trace-hints` on an op and on a terminator, at each constructor (track TRM, run one)

Written by `S/trm/genops.py`.  `Opt.traceKey`, `frameNoKey`, `Opt.notCrashing`, `Opt.finQuiet` are definitions by
one `match`: named in a `simp` set they open at a VARIABLE into the whole `match` (25 branches at an op), and the
scripts then carry it through every step.  The entries of `tools/linkgen/spec-trm.txt` name these equations.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

theorem traceKey_imm (n : Noun) (d : Nat) : Opt.traceKey (Pole.imm n d) = none := rfl
theorem frameNoKey_imm (n : Noun) (d : Nat) : frameNoKey (Pole.imm n d) = none := rfl
theorem notCrashing_imm (n : Noun) (d : Nat) : Opt.notCrashing (Pole.imm n d) = true := rfl
theorem traceKey_mov (s d : Nat) : Opt.traceKey (Pole.mov s d) = none := rfl
theorem frameNoKey_mov (s d : Nat) : frameNoKey (Pole.mov s d) = none := rfl
theorem notCrashing_mov (s d : Nat) : Opt.notCrashing (Pole.mov s d) = true := rfl
theorem traceKey_inc (s d : Nat) : Opt.traceKey (Pole.inc s d) = none := rfl
theorem frameNoKey_inc (s d : Nat) : frameNoKey (Pole.inc s d) = none := rfl
theorem notCrashing_inc (s d : Nat) : Opt.notCrashing (Pole.inc s d) = false := rfl
theorem traceKey_con (h t d : Nat) : Opt.traceKey (Pole.con h t d) = none := rfl
theorem frameNoKey_con (h t d : Nat) : frameNoKey (Pole.con h t d) = none := rfl
theorem notCrashing_con (h t d : Nat) : Opt.notCrashing (Pole.con h t d) = true := rfl
theorem traceKey_hed (s d : Nat) : Opt.traceKey (Pole.hed s d) = none := rfl
theorem frameNoKey_hed (s d : Nat) : frameNoKey (Pole.hed s d) = none := rfl
theorem notCrashing_hed (s d : Nat) : Opt.notCrashing (Pole.hed s d) = true := rfl
theorem traceKey_tal (s d : Nat) : Opt.traceKey (Pole.tal s d) = none := rfl
theorem frameNoKey_tal (s d : Nat) : frameNoKey (Pole.tal s d) = none := rfl
theorem notCrashing_tal (s d : Nat) : Opt.notCrashing (Pole.tal s d) = true := rfl
theorem traceKey_cel (p : Nat) : Opt.traceKey (Pole.cel p) = none := rfl
theorem frameNoKey_cel (p : Nat) : frameNoKey (Pole.cel p) = none := rfl
theorem notCrashing_cel (p : Nat) : Opt.notCrashing (Pole.cel p) = false := rfl
theorem traceKey_lob (p : Nat) : Opt.traceKey (Pole.lob p) = none := rfl
theorem frameNoKey_lob (p : Nat) : frameNoKey (Pole.lob p) = none := rfl
theorem notCrashing_lob (p : Nat) : Opt.notCrashing (Pole.lob p) = false := rfl
theorem traceKey_equ (l r : Nat) : Opt.traceKey (Pole.equ l r) = none := rfl
theorem frameNoKey_equ (l r : Nat) : frameNoKey (Pole.equ l r) = none := rfl
theorem notCrashing_equ (l r : Nat) : Opt.notCrashing (Pole.equ l r) = true := rfl
theorem traceKey_hsp (n : Nat) (f : Noun) : Opt.traceKey (Pole.hsp n f) = none := rfl
theorem frameNoKey_hsp (n : Nat) (f : Noun) : frameNoKey (Pole.hsp n f) = none := rfl
theorem notCrashing_hsp (n : Nat) (f : Noun) : Opt.notCrashing (Pole.hsp n f) = true := rfl
theorem traceKey_hse (n : Nat) (f : Noun) : Opt.traceKey (Pole.hse n f) = none := rfl
theorem frameNoKey_hse (n : Nat) (f : Noun) : frameNoKey (Pole.hse n f) = none := rfl
theorem notCrashing_hse (n : Nat) (f : Noun) : Opt.notCrashing (Pole.hse n f) = true := rfl
theorem traceKey_hdp (n : Nat) (p : Nat) (f : Noun) : Opt.traceKey (Pole.hdp n p f) = if n = Tag.spot ∨ n = Tag.mean then some (true, Opt.TKey.clue n p) else none := rfl
theorem frameNoKey_hdp (n : Nat) (p : Nat) (f : Noun) : frameNoKey (Pole.hdp n p f) = if n = Tag.hunk ∨ n = Tag.hand ∨ n = Tag.lose then some (true, none) else none := rfl
theorem notCrashing_hdp (n : Nat) (p : Nat) (f : Noun) : Opt.notCrashing (Pole.hdp n p f) = true := rfl
theorem traceKey_hde (n : Nat) (p : Nat) (f : Noun) : Opt.traceKey (Pole.hde n p f) = if n = Tag.spot ∨ n = Tag.mean then some (false, Opt.TKey.clue n p) else none := rfl
theorem frameNoKey_hde (n : Nat) (p : Nat) (f : Noun) : frameNoKey (Pole.hde n p f) = if n = Tag.hunk ∨ n = Tag.hand ∨ n = Tag.lose then some (false, none) else none := rfl
theorem notCrashing_hde (n : Nat) (p : Nat) (f : Noun) : Opt.notCrashing (Pole.hde n p f) = true := rfl
theorem traceKey_hmp (a : Bell) (v : List Nat) (f : Noun) : Opt.traceKey (Pole.hmp a v f) = some (true, Opt.TKey.defer a v f) := rfl
theorem frameNoKey_hmp (a : Bell) (v : List Nat) (f : Noun) : frameNoKey (Pole.hmp a v f) = none := rfl
theorem notCrashing_hmp (a : Bell) (v : List Nat) (f : Noun) : Opt.notCrashing (Pole.hmp a v f) = true := rfl
theorem traceKey_hme (a : Bell) (v : List Nat) (f : Noun) : Opt.traceKey (Pole.hme a v f) = some (false, Opt.TKey.defer a v f) := rfl
theorem frameNoKey_hme (a : Bell) (v : List Nat) (f : Noun) : frameNoKey (Pole.hme a v f) = none := rfl
theorem notCrashing_hme (a : Bell) (v : List Nat) (f : Noun) : Opt.notCrashing (Pole.hme a v f) = true := rfl
theorem traceKey_hcp (n : Noun) (f : Noun) : Opt.traceKey (Pole.hcp n f) = some (true, Opt.TKey.konst n f) := rfl
theorem frameNoKey_hcp (n : Noun) (f : Noun) : frameNoKey (Pole.hcp n f) = none := rfl
theorem notCrashing_hcp (n : Noun) (f : Noun) : Opt.notCrashing (Pole.hcp n f) = true := rfl
theorem traceKey_hce (n : Noun) (f : Noun) : Opt.traceKey (Pole.hce n f) = some (false, Opt.TKey.konst n f) := rfl
theorem frameNoKey_hce (n : Noun) (f : Noun) : frameNoKey (Pole.hce n f) = none := rfl
theorem notCrashing_hce (n : Noun) (f : Noun) : Opt.notCrashing (Pole.hce n f) = true := rfl
theorem traceKey_spy (e p d : Nat) : Opt.traceKey (Pole.spy e p d) = none := rfl
theorem frameNoKey_spy (e p d : Nat) : frameNoKey (Pole.spy e p d) = none := rfl
theorem notCrashing_spy (e p d : Nat) : Opt.notCrashing (Pole.spy e p d) = false := rfl
theorem traceKey_nok (u f d : Nat) : Opt.traceKey (Pole.nok u f d) = none := rfl
theorem frameNoKey_nok (u f d : Nat) : frameNoKey (Pole.nok u f d) = none := rfl
theorem notCrashing_nok (u f d : Nat) : Opt.notCrashing (Pole.nok u f d) = false := rfl
theorem traceKey_cal (a : Bell) (v : List Nat) (d : Nat) : Opt.traceKey (Pole.cal a v d) = none := rfl
theorem frameNoKey_cal (a : Bell) (v : List Nat) (d : Nat) : frameNoKey (Pole.cal a v d) = none := rfl
theorem notCrashing_cal (a : Bell) (v : List Nat) (d : Nat) : Opt.notCrashing (Pole.cal a v d) = false := rfl
theorem traceKey_caf (a : Bell) (v : List Nat) (d : Nat) (n : Ring) : Opt.traceKey (Pole.caf a v d n) = none := rfl
theorem frameNoKey_caf (a : Bell) (v : List Nat) (d : Nat) (n : Ring) : frameNoKey (Pole.caf a v d n) = none := rfl
theorem notCrashing_caf (a : Bell) (v : List Nat) (d : Nat) (n : Ring) : Opt.notCrashing (Pole.caf a v d n) = false := rfl
theorem traceKey_cam (a : Bell) (v : List Nat) (d : Nat) (k : Noun) : Opt.traceKey (Pole.cam a v d k) = none := rfl
theorem frameNoKey_cam (a : Bell) (v : List Nat) (d : Nat) (k : Noun) : frameNoKey (Pole.cam a v d k) = none := rfl
theorem notCrashing_cam (a : Bell) (v : List Nat) (d : Nat) (k : Noun) : Opt.notCrashing (Pole.cam a v d k) = false := rfl
theorem traceKey_csl (a : Bell) (s d : Nat) : Opt.traceKey (Pole.csl a s d) = none := rfl
theorem frameNoKey_csl (a : Bell) (s d : Nat) : frameNoKey (Pole.csl a s d) = none := rfl
theorem notCrashing_csl (a : Bell) (s d : Nat) : Opt.notCrashing (Pole.csl a s d) = false := rfl
theorem traceKey_csf (a : Bell) (s d : Nat) (n : Ring) : Opt.traceKey (Pole.csf a s d n) = none := rfl
theorem frameNoKey_csf (a : Bell) (s d : Nat) (n : Ring) : frameNoKey (Pole.csf a s d n) = none := rfl
theorem notCrashing_csf (a : Bell) (s d : Nat) (n : Ring) : Opt.notCrashing (Pole.csf a s d n) = false := rfl
theorem traceKey_csm (a : Bell) (s d : Nat) (k : Noun) : Opt.traceKey (Pole.csm a s d k) = none := rfl
theorem frameNoKey_csm (a : Bell) (s d : Nat) (k : Noun) : frameNoKey (Pole.csm a s d k) = none := rfl
theorem notCrashing_csm (a : Bell) (s d : Nat) (k : Noun) : Opt.notCrashing (Pole.csm a s d k) = false := rfl

theorem finQuiet_clq (s : Nat) (z o : Jmp) : Opt.finQuiet (Termin.clq s z o) = true := rfl
theorem finQuiet_eqq (l r : Nat) (z o : Jmp) : Opt.finQuiet (Termin.eqq l r z o) = true := rfl
theorem finQuiet_brn (s : Nat) (z o : Jmp) : Opt.finQuiet (Termin.brn s z o) = false := rfl
theorem finQuiet_brz (s : Nat) (z o : Jmp) : Opt.finQuiet (Termin.brz s z o) = true := rfl
theorem finQuiet_hop (t : Jmp) : Opt.finQuiet (Termin.hop t) = true := rfl
theorem finQuiet_jmp (a : Bell) (v : List Nat) : Opt.finQuiet (Termin.jmp a v) = false := rfl
theorem finQuiet_jmf (a : Bell) (v : List Nat) (n : Ring) : Opt.finQuiet (Termin.jmf a v n) = false := rfl
theorem finQuiet_jsp (a : Bell) (s : Nat) : Opt.finQuiet (Termin.jsp a s) = false := rfl
theorem finQuiet_jsf (a : Bell) (s : Nat) (n : Ring) : Opt.finQuiet (Termin.jsf a s n) = false := rfl
theorem finQuiet_don (s : Nat) : Opt.finQuiet (Termin.don s) = false := rfl
theorem finQuiet_bom (o : Option Nat) : Opt.finQuiet (Termin.bom o) = false := rfl
theorem finQuiet_lti (n : Nat) (s : Nat) (z o : Jmp) : Opt.finQuiet (Termin.lti n s z o) = false := rfl

#print axioms traceKey_hdp
#print axioms finQuiet_lti

end Link
end Formalization
