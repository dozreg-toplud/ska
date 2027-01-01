import proofs.Link.Restated.TrimT
import proofs.Link.Library.TSet
import proofs.Link.Library.MapOps
import proofs.Link.Library.Lists
import proofs.Link.Library.UrnBy
import proofs.Link.Support.StdLib
import proofs.Link.Molds.Op

/-!
# Facts for the links of the bells of `+trim-trace-hints`

What the entries of `proofs/generated/tools/linkgen/spec-39.txt` name in `extra`, `pre` and `alts`.

* The nouns: `siteN` (a site `[o i]`), `ksetN` (`(set site)`), `kendsN` (`(map site site)`), at the key `pairKey`.
* The library's links at those nouns, in the forms that the runs meet: `kPut_link`, `kHas_link`, `kHasS_link`,
  `kGas_link`, `kGas2_link`, `eGet_link`, `ePut_link`, `stkInit_link`; `kset_empty`, `kends_empty`.
* The tests on the tag of an op, each as ONE step.  The Nock tests the tag of an op by a chain of comparisons; run
  branch by branch by a script, the chain multiplies with everything behind it.  Here each piece of nomm is folded
  into a run of its own name before the simp set opens it (`pushB_fold`, used downwards: `'↓pushB_fold'` in an
  entry's `extra`), and the named run has its value as the restated function writes it (`pushB_val`: the flag of
  `isPush op`), proved once by the cases of the op.  The pieces of the trap over a body read the tag at the axis
  236 of its subject (`pushB`, `stayB`, `popB`, `quietB`), those of the trap of the result at the axis 116
  (`pushO`, `popO`).
* The gate of the `+urn:by` and the walk's end: `urnWalk_link`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana

/-! ## The nouns -/

/-- A site as a noun: `[o i]`. -/
def siteN (s : Nat × Nat) : Noun := C (A s.1) (A s.2)

theorem siteN_mk (o i : Nat) : siteN (o, i) = C (A o) (A i) := rfl

theorem siteN_inj (a b : Nat × Nat) : siteN a = siteN b ↔ a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp [siteN]

theorem siteN_enc : (pairKey.enc : Nat × Nat → Noun) = siteN := rfl

/-- `(set site)` as a noun. -/
noncomputable def ksetN (s : KSet) : Noun := @Treap.setNoun FinMap _ (Nat × Nat) pairKey s

/-- `(map site site)` as a noun. -/
noncomputable def kendsN (e : KEnds) : Noun := @Treap.toNoun FinMap _ (Nat × Nat) (Nat × Nat) pairKey siteN e

/-- The noun of the empty map of the driver. -/
theorem fm_toNoun_empty {κ ν : Type} [DecidableEq κ] [TKey κ] (f : ν → Noun) :
    Treap.toNoun f (Treap.empty : FinMap κ ν) = A 0 := by
  refine isMap_ext (FinMap.isMap_toNoun f _) IsMap.nil (fun kn vn => ?_)
  constructor
  · intro h
    obtain ⟨k, v, h1, -, -⟩ := (FinMap.get_toNoun f _ _ _).1 h
    exact absurd (show (none : Option ν) = some v from h1) (by simp)
  · intro h
    exact absurd h Get_atom

/-- The noun of the empty set of sites: the bunt of `keep`. -/
theorem kset_empty : ksetN kEmpty = A 0 := by
  letI : TKey (Nat × Nat) := pairKey
  have h : Treap.toNoun (M := FinMap) (fun (_ : Unit) => A 0) (Treap.empty : KSet) = A 0 := fm_toNoun_empty _
  have e : Treap.setNoun (Treap.empty : KSet)
      = FinMap.unMap (Treap.toNoun (M := FinMap) (fun (_ : Unit) => A 0) (Treap.empty : KSet)) := rfl
  show Treap.setNoun (Treap.empty : KSet) = A 0
  rw [e, h]
  rfl

/-- The noun of the empty map of ends: the bunt of `ends`. -/
theorem kends_empty : kendsN eEmpty = A 0 :=
  letI : TKey (Nat × Nat) := pairKey
  fm_toNoun_empty siteN

/-! ## The library at these nouns -/

theorem kPut_link (lib : Lib) (s : KSet) (o i : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C «in».put.battery (C (C (A o) (A i)) (C «in».battery (C (ksetN s) layer2)))) «in».put.battery
      = some (Tone.zero (ksetN (kPut s (o, i)))) :=
  letI : TKey (Nat × Nat) := pairKey
  putInT_link lib s (o, i) gul tr

theorem kHas_link (lib : Lib) (s : KSet) (o i : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C «in».has.battery (C (C (A o) (A i)) (C «in».battery (C (ksetN s) layer2)))) «in».has.battery
      = some (Tone.zero (flag (kHas s (o, i)))) :=
  letI : TKey (Nat × Nat) := pairKey
  hasInT_link lib s (o, i) gul tr

/-- `+has:in` at a site read from `ends`. -/
theorem kHasS_link (lib : Lib) (s : KSet) (e : Nat × Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C «in».has.battery (C (siteN e) (C «in».battery (C (ksetN s) layer2)))) «in».has.battery
      = some (Tone.zero (flag (kHas s e))) :=
  letI : TKey (Nat × Nat) := pairKey
  hasInT_link lib s e gul tr

theorem kGas_link (lib : Lib) (s : KSet) (l : List (Nat × Nat)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C «in».gas.battery (C (listNoun siteN l) (C «in».battery (C (ksetN s) layer2)))) «in».gas.battery
      = some (Tone.zero (ksetN (kGas s l))) :=
  letI : TKey (Nat × Nat) := pairKey
  gasInT_link lib s l gul tr

/-- `(~(gas in keep) ~[a c])`. -/
theorem kGas2_link (lib : Lib) (s : KSet) (a c : Nat × Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C «in».gas.battery (C (C (siteN a) (C (siteN c) (A 0))) (C «in».battery (C (ksetN s) layer2))))
      «in».gas.battery = some (Tone.zero (ksetN (kGas s [a, c]))) :=
  kGas_link lib s [a, c] gul tr

theorem eGet_link (lib : Lib) (e : KEnds) (o i : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.get.battery (C (C (A o) (A i)) (C by.battery (C (kendsN e) layer2)))) by.get.battery
      = some (Tone.zero (unitNoun siteN (eGet e (o, i)))) :=
  letI : TKey (Nat × Nat) := pairKey
  getByT_link lib siteN e (o, i) gul tr

theorem ePut_link (lib : Lib) (e : KEnds) (o i : Nat) (v : Nat × Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (C (A o) (A i)) (siteN v)) (C by.battery (C (kendsN e) layer2))))
      by.put.battery = some (Tone.zero (kendsN (ePut e (o, i) v))) :=
  letI : TKey (Nat × Nat) := pairKey
  putByT_link lib siteN e (o, i) v gul tr

/-- **`(~(put by *(map @uwoo (list site))) 0w0 ~)`**: the start of `stk`. -/
theorem stkInit_link (lib : Lib) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A 0) (A 0)) (C by.battery (C (A 0) layer2)))) by.put.battery
      = some (Tone.zero (HoonMap.toNoun (listNoun siteN) (HoonMap.put (HoonMap.empty : KStk) 0 []))) := by
  have h := putBy_link lib (listNoun siteN) (HoonMap.empty : KStk) 0 [] gul tr
  rw [HoonMap.toNoun_empty] at h
  exact h

/-! ## The tests on the tag of an op -/

local macro "pushTree% " ax:num : term => `(
  (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 $ax)) (Nomm.n1 (A 0))
    (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 $ax)) (Nomm.n1 (A 0))
      (Nomm.n5 (Nomm.n1 (A 7369832)) (Nomm.n0 $ax)))))

local macro "stayTree% " : term => `(
  (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369832)) (Nomm.n0 236))
    (Nomm.n6
      (Nomm.n6
        (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 474)) (Nomm.n1 (A 0))
          (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 474)))
        (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
      (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))
    (Nomm.n1 (A 1))))

local macro "popTree% " ax:num : term => `((Nomm.n5 (Nomm.n1 (A 6648936)) (Nomm.n0 $ax)))

local macro "quietTree% " : term => `(
  (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7761773)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102836)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7696741)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369576)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648936)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369832)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237475)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6579560)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648680)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 236))))))))))))))))

/-- The simp set that runs a piece on an op at a constructor. -/
local macro "op_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
    simp [nommG, nock_exec, eqCode, Pole.toNoun_imm, Pole.toNoun_mov, Pole.toNoun_inc, Pole.toNoun_con, Pole.toNoun_hed, Pole.toNoun_tal, Pole.toNoun_cel, Pole.toNoun_lob, Pole.toNoun_equ, Pole.toNoun_hsp, Pole.toNoun_hse, Pole.toNoun_hdp, Pole.toNoun_hde, Pole.toNoun_hmp, Pole.toNoun_htp, Pole.toNoun_hcp, Pole.toNoun_hte, Pole.toNoun_spy, Pole.toNoun_nok, Pole.toNoun_cal, Pole.toNoun_caf, Pole.toNoun_cam, Pole.toNoun_csl, Pole.toNoun_csf, Pole.toNoun_csm, Pole.toNoun_rtl,
      Tag.imm, Tag.mov, Tag.inc, Tag.con, Tag.hed, Tag.tal, Tag.cel, Tag.lob, Tag.equ, Tag.hsp, Tag.hse, Tag.hdp, Tag.hde, Tag.hmp, Tag.htp, Tag.hcp, Tag.hte, Tag.spy, Tag.nok, Tag.cal, Tag.caf, Tag.cam, Tag.csl, Tag.csf, Tag.csm, Tag.rtl, Tag.spot, Tag.mean, Tag.hunk, Tag.hand, Tag.lose, TraceTag.toNat,
      isPush, pushStay, isPop, Opt.notCrashing, flag, $ts,*])

/-- `?=(?(%htp %hmp %hcp) -.i.body)` in the trap over a body. -/
noncomputable def pushB (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : Option Tone :=
  nommG lib gul tr x (pushTree% 236)

theorem pushB_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) :
    nommG lib gul tr x (pushTree% 236) = pushB lib gul tr x := rfl

theorem pushB_val (lib : Lib) (gul : Noun) (tr : Trace) (a h i g t m : Noun) (op : Pole) :
    pushB lib gul tr (C a (C h (C (C i (C g (C op.toNoun t))) m))) = some (Tone.zero (flag (isPush op))) := by
  unfold pushB
  cases op <;> op_simp []

/-- `&(?=(%htp -.i.body) !?=(?(%spot %mean) n.i.body))` in the trap over a body. -/
noncomputable def stayB (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : Option Tone :=
  nommG lib gul tr x (stayTree%)

theorem stayB_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) :
    nommG lib gul tr x (stayTree%) = stayB lib gul tr x := rfl

theorem stayB_val (lib : Lib) (gul : Noun) (tr : Trace) (a h i g t m : Noun) (op : Pole) :
    stayB lib gul tr (C a (C h (C (C i (C g (C op.toNoun t))) m))) = some (Tone.zero (flag (pushStay op))) := by
  unfold stayB
  cases op
  case htp n p f => cases n <;> op_simp []
  all_goals op_simp []

/-- `?=(%hte -.i.body)` in the trap over a body. -/
noncomputable def popB (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : Option Tone :=
  nommG lib gul tr x (popTree% 236)

theorem popB_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) :
    nommG lib gul tr x (popTree% 236) = popB lib gul tr x := rfl

theorem popB_val (lib : Lib) (gul : Noun) (tr : Trace) (a h i g t m : Noun) (op : Pole) :
    popB lib gul tr (C a (C h (C (C i (C g (C op.toNoun t))) m))) = some (Tone.zero (flag (isPop op))) := by
  unfold popB
  cases op <;> op_simp []

/-- `?=(pole-not-crashing -.i.body)` in the trap over a body. -/
noncomputable def quietB (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : Option Tone :=
  nommG lib gul tr x (quietTree%)

theorem quietB_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) :
    nommG lib gul tr x (quietTree%) = quietB lib gul tr x := rfl

theorem quietB_val (lib : Lib) (gul : Noun) (tr : Trace) (a h i g t m : Noun) (op : Pole) :
    quietB lib gul tr (C a (C h (C (C i (C g (C op.toNoun t))) m)))
      = some (Tone.zero (flag (Opt.notCrashing op))) := by
  unfold quietB
  cases op <;> op_simp []

/-- `?(%htp %hmp %hcp)` of the `?+` in the trap of the result. -/
noncomputable def pushO (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : Option Tone :=
  nommG lib gul tr x (pushTree% 116)

theorem pushO_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) :
    nommG lib gul tr x (pushTree% 116) = pushO lib gul tr x := rfl

theorem pushO_val (lib : Lib) (gul : Noun) (tr : Trace) (r h i t m : Noun) (op : Pole) :
    pushO lib gul tr (C r (C h (C (C i (C op.toNoun t)) m))) = some (Tone.zero (flag (isPush op))) := by
  unfold pushO
  cases op <;> op_simp []

/-- `%hte` of the `?+` in the trap of the result. -/
noncomputable def popO (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : Option Tone :=
  nommG lib gul tr x (popTree% 116)

theorem popO_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) :
    nommG lib gul tr x (popTree% 116) = popO lib gul tr x := rfl

theorem popO_val (lib : Lib) (gul : Noun) (tr : Trace) (r h i t m : Noun) (op : Pole) :
    popO lib gul tr (C r (C h (C (C i (C op.toNoun t)) m))) = some (Tone.zero (flag (isPop op))) := by
  unfold popO
  cases op <;> op_simp []

/-! ## The terminator -/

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
theorem finQuiet_dox (v : List Nat) (n : Rets) : Opt.finQuiet (Termin.dox v n) = false := rfl
theorem finQuiet_bom (o : Option Nat) : Opt.finQuiet (Termin.bom o) = false := rfl
theorem finQuiet_lti (n s : Nat) (z o : Jmp) : Opt.finQuiet (Termin.lti n s z o) = false := rfl

local macro "finQuietTree% " : term => `(
  (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 118)) (Nomm.n1 (A 0))
    (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 118)) (Nomm.n1 (A 0))
      (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 118)) (Nomm.n1 (A 0))
        (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 118))))))

/-- `?=(?(%clq %eqq %brz %hop) -.fin.b)` in the walk, run where `g` and `end` stand over the block. -/
noncomputable def finQuietW (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) : Option Tone :=
  nommG lib gul tr x (finQuietTree%)

theorem finQuietW_fold (lib : Lib) (gul : Noun) (tr : Trace) (x : Noun) :
    nommG lib gul tr x (finQuietTree%) = finQuietW lib gul tr x := rfl

/-- **The test of a quiet terminator as one step**: the flag of the model's `Opt.finQuiet`. -/
theorem finQuietW_val (lib : Lib) (gul : Noun) (tr : Trace) (g e p q r : Noun) (fin : Termin) :
    finQuietW lib gul tr (C g (C e (C (C p (C q fin.toNoun)) r))) = some (Tone.zero (flag (Opt.finQuiet fin))) := by
  unfold finQuietW
  cases fin <;>
    simp [nommG, nock_exec, eqCode, Termin.toNoun_clq, Termin.toNoun_eqq, Termin.toNoun_brn, Termin.toNoun_brz, Termin.toNoun_hop, Termin.toNoun_jmp, Termin.toNoun_jmf, Termin.toNoun_jsp, Termin.toNoun_jsf, Termin.toNoun_don, Termin.toNoun_dox, Termin.toNoun_bom, Termin.toNoun_lti, Tag.clq, Tag.eqq, Tag.brn, Tag.brz, Tag.hop, Tag.jmp, Tag.jmf, Tag.jsp, Tag.jsf, Tag.don, Tag.dox, Tag.bom, Tag.lti, finQuiet_clq, finQuiet_eqq, finQuiet_brn, finQuiet_brz, finQuiet_hop, finQuiet_jmp, finQuiet_jmf, finQuiet_jsp, finQuiet_jsf, finQuiet_don, finQuiet_dox, finQuiet_bom, finQuiet_lti, flag]

/-! ## The end of the walk -/

/-- **The `+urn:by` at the end of the walk**: with the gate `[bp bs W]` linked at every block of the map on
`blobC`, the Nock of `+urn:by` returns the model's `trimRun`.  The gate's context is the trap of the walk, written
out to `keep`, `ends` and `stk`, so that a rewrite with this link reads the three off the run. -/
theorem urnWalk_link (lib : Lib) (bl : BlM) (stk : KStk) (keep : KSet) (ends : KEnds) {bp bs fw wk rest B ctx : Noun}
    (hf : ∀ (k : Nat) (v : Blob), HoonMap.get bl k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (A k) v.toNoun)
        (C fw (C wk (C (C (ksetN keep) (kendsN ends)) (C (HoonMap.toNoun (listNoun siteN) stk) rest)))))) bp
        = some (Tone.zero (blobC stk keep ends k v).toNoun))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C urnBattery (C (C bp (C bs
        (C fw (C wk (C (C (ksetN keep) (kendsN ends)) (C (HoonMap.toNoun (listNoun siteN) stk) rest))))))
        (C B (C (HoonMap.toNoun Blob.toNoun bl) ctx)))) urnBattery
      = some (Tone.zero (HoonMap.toNoun Blob.toNoun (Opt.trimRun bl (tstOf stk keep ends)))) :=
  urnBy_link lib Blob.toNoun Blob.toNoun (blobC stk keep ends) rfl (trimRun_getC bl stk keep ends) hf gul tr

end Link
end Formalization
