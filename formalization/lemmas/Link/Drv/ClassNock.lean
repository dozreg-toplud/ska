import lemmas.Link.Drv.BodyAlone
import lemmas.Link.Drv.CompileScc
import lemmas.Link.Lib.MapOps
import lemmas.Link.Lib.TSet
import lemmas.Link.ModelEq.KTree
import lemmas.Hoon.RollUni

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Nock of the passes of `+compile-scc-in` on the pill's formula (track DRV, run five)

`BodyInv.lean` takes the Nock of the passes as six functions on nouns (`ClassN`) with the equations of the Hoon
text between them (`ClassLaws`).  Here the functions get their instance on the pill and the equations are proved
of the pill's formula, in plain `nock`, by hand: the formula of `s6/compile-scc-in/$` is `fol3` of table `Drv`
(`compile_scc_in_hit_fol`), cut into its parts by the kernel (`fol3_skel`; the nouns below are written by
`S/drv/r5/mk.py` from the dump's formula, and `fol3_skel` checks them against the table).

Hoon (`desk/lib/nock-compilation.hoon` 3461 to 3655):

```hoon
?:  (levy ~(tap in scc) ~(has by nary.cache))  ..            ::  csiLevyF, csiHitF
=|  map-local=(map bell straight)
=/  kids=(jug bell bell)  ..                                 ::  csiKidsF
=/  done=?  &(?=([* ~ ~] scc) !(~(has ju kids) n.scc n.scc)) ::  csiDoneF
=/  member  ..                                               ::  csiMemMk: the gate [csiMemBody csiMemBunt ctx]
=/  final                                                    ::  csiFinMk: the gate [csiFinBody bunt [member ctx]]
  |=  [keep=? map-local=(map bell straight) cache=comp-cache]
  =;  [m=(map bell straight) c=comp-cache]
    [m c(nary (~(uni by nary.c) m))]                         ::  csiFinKF
  %+  roll  ~(tap in scc)                                    ::  csiFinRoll
  |=  [b=bell m=_map-local c=_cache]
  =/  r  (member b %done keep m ~ c)
  [+<.r +>.r]                                                ::  csiFinGate
?:  done  (final | map-local cache)                          ::  csiAloneF
..                                                           ::  csiFixF
```

* **The instance**: the gate of the roll of `final` reads of its core only `member` and `keep`, so it is a
  function of the gate `member` alone: `finG mb mc keep [m c] b` slams `member` (battery `mb`, context `mc`) on
  `[b %done keep m ~ c]` and returns `[+<.r +>.r]` (`finGate_run`).  What stands behind the roll reads only the
  roll's product and the library: `finKG` (`finK_run`).
* **`finBody_run`**: the body of `final` on its core is `finKG` of the roll of `finG` over `~(tap in scc)`, an
  equation of `Option Noun` (`roll_gate_M`: the roll of a gate that may crash).
* **`finKG_law`**: `ClassLaws.finK` of `finKG` (`+uni:by`: `uni_by`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Gen.Drv

/-! ## The parts of the formula (written by `S/drv/r5/mk.py`, checked by `fol3_skel`) -/

noncomputable section Parts

/-- The part at axis 17178672893 of `fol3`. -/
def csiFinGate : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 0) (A 62)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1701736292)))) (C (C (A 0) (A 124)) (C (C (A 0) (A 58)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 59)))))))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 10)) (C (A 0) (A 11)))))

/-- The part at axis 2088829 of `fol3`. -/
def csiKidsGate : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 2097151)))) (C (A 9) (C (A 85) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 2027))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 252))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))

/-- The part at axis 1048503 of `fol3`. -/
def csiFinKF : Noun :=
  (C (C (A 0) (A 4)) (C (A 10) (C (C (A 2) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 686) (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2))))))))) (C (A 0) (A 5)))))

/-- The part at axis 1048502 of `fol3`. -/
def csiFinRoll : Noun :=
  (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 0) (A 2044))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (C (A 7) (C (C (A 9) (C (A 382) (C (A 0) (A 8191)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (C (A 1) csiFinGate) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))

/-- The part at axis 262125 of `fol3`. -/
def csiFinBody : Noun :=
  (C (A 8) (C csiFinRoll csiFinKF))

/-- The part at axis 262061 of `fol3` (1064 cells), kept whole. -/
def csiMemBody : Noun := (slot? 262061 fol3).getD (A 0)

/-- The part at axis 131071 of `fol3` (1035 cells), kept whole. -/
def csiFixF : Noun := (slot? 131071 fol3).getD (A 0)

/-- The part at axis 131070 of `fol3`. -/
def csiAloneF : Noun :=
  (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))) (C (C (A 0) (A 126)) (C (A 0) (A 4087))))) (C (A 0) (A 2))))))))

/-- The part at axis 131029 of `fol3` (12 cells), kept whole. -/
def csiMemBunt : Noun := (slot? 131029 fol3).getD (A 0)

/-- The part at axis 16382 of `fol3`. -/
def csiFinMk : Noun :=
  (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))) (C (C (A 1) csiFinBody) (C (A 0) (A 1)))))

/-- The part at axis 4094 of `fol3`. -/
def csiMemMk : Noun :=
  (C (A 7) (C (C (A 8) (C (C (A 1) csiMemBunt) (C (C (A 1) csiMemBody) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 2239160375956875739957595978166115) (C (C (A 0) (A 1048575)) (A 0))))) (C (A 0) (A 1))))))

/-- The part at axis 1022 of `fol3`. -/
def csiDoneF : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 60))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 121))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 242)))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 243)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 1048575)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 248)) (C (A 0) (A 248)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

/-- The part at axis 254 of `fol3`. -/
def csiKidsF : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 524287)))) (C (A 9) (C (A 383) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (C (C (A 1) csiKidsGate) (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))))

/-- The part at axis 14 of `fol3` (90 cells), kept whole. -/
def csiHitF : Noun := (slot? 14 fol3).getD (A 0)

/-- The part at axis 6 of `fol3`. -/
def csiLevyF : Noun :=
  (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 262143)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))

/-- The part at axis 1 of `fol3`. -/
def csiSkel : Noun :=
  (C (A 6) (C csiLevyF (C csiHitF (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C csiKidsF (C (A 8) (C csiDoneF (C (A 8) (C csiMemMk (C (A 8) (C csiFinMk (C (A 6) (C (C (A 0) (A 14)) (C csiAloneF csiFixF))))))))))))))))

end Parts

/-- **The formula of `+compile-scc-in` is its skeleton**: the kernel's check of the nouns above. -/
theorem fol3_skel : fol3 = csiSkel := by kernel_rfl


/-! ## The gate of the roll of `final` -/

/-- **The gate of the roll of `final`** as a function of the gate `member` (battery `mb`, context `mc`): on the
accumulator `[m c]` and the bell `b`, `(member b %done keep m ~ c)`, then `[+<.r +>.r]`. -/
def finG (mb mc keepN : Noun) (acc b : Noun) : Option Noun :=
  match acc with
  | Noun.cell m c =>
    (nock (C mb (C (C b (C (A 1701736292) (C keepN (C m (C (A 0) c))))) mc)) mb).bind fun r =>
      (slot? 6 r).bind fun x => (slot? 7 r).bind fun y => some (C x y)
  | Noun.atom _ => none

/-- The gate of the roll of `final`, on the core of `final` whose context starts with the gate `member`. -/
theorem finGate_run (fb k ml ca mb mu mc rest x acc : Noun) :
    nock (C csiFinGate (C (C x acc) (C fb (C (C k (C ml ca)) (C (C mb (C mu mc)) rest))))) csiFinGate =
      finG mb mc k acc x := by
  unfold csiFinGate finG
  cases acc with
  | atom n => simp [nock_exec]
  | cell m c =>
    simp [nock_exec]


/-! ## Behind the roll of `final` -/

/-- **Behind the roll of `final`** (Hoon 3649, 3650): `[m c(nary (~(uni by nary.c) m))]`, on the roll's product. -/
def finKG (p : Noun) : Option Noun :=
  match p with
  | Noun.cell m (Noun.cell nary rest) =>
    (nock (C by.uni.battery (C m (C by.battery (C nary layer2)))) by.uni.battery).bind fun u =>
      some (C m (C u rest))
  | _ => none

/-- The formula behind the roll of `final` reads the roll's product and the library only. -/
theorem finK_run (p FC : Noun) (hl : slot? 16777215 FC = some layer2) : nock (C p FC) csiFinKF = finKG p := by
  unfold csiFinKF finKG
  rcases p with n | ⟨m, n | ⟨nary, rest⟩⟩
  · simp [nock_exec]
  · simp [nock_exec, hl, by.arm_at, by_arm, by.uni.arm_at, uni_by_arm]
  · simp [nock_exec, hl, by.arm_at, by_arm, by.uni.arm_at, uni_by_arm]
    generalize nock _ by.uni.battery = o
    cases o <;> rfl


/-- **`ClassLaws.finK` of the pill** (Hoon 3649, 3650): the map goes into `nary.cache`, the map's value at a
common key (`+uni:by`). -/
theorem finKG_law (m : FinMap Bell (Straight TM)) (c : CacheX) : ∃ n' : FinMap Bell (Straight TM),
    (∀ a, Treap.get n' a = (Treap.get m a).or (Treap.get c.nary a)) ∧
    finKG (C (mapN m) (Frame.cacheNoun c)) = some (C (mapN m) (Frame.cacheNoun { c with nary := n' })) := by
  refine ⟨KTr.uniF c.nary m, fun a => ?_, ?_⟩
  · show (m.1 a).orElse (fun _ => c.nary.1 a) = (m.1 a).or (c.nary.1 a)
    cases m.1 a <;> rfl
  · have h := nock_of_minkR (uniByT_l2 rpLib Straight.toNoun c.nary m (KTr.uniF c.nary m) (A 0) [] (fun k => rfl))
    show finKG (C (mapN m) (C (FinMap.toNoun Straight.toNoun c.nary) _)) = _
    have h' : nock (C by.uni.battery (C (mapN m) (C by.battery (C (FinMap.toNoun Straight.toNoun c.nary) layer2))))
        by.uni.battery = some (FinMap.toNoun Straight.toNoun (KTr.uniF c.nary m)) := h
    unfold finKG
    simp only []
    rw [h']
    rfl


/-! ## The body of `final` -/

/-- The bunt of `bell`, which the gate of a roll over bells computes for its sample: on the outer context. -/
def csiBellF : Noun := C (A 7) (C (C (A 9) (C (A 382) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))

/-- The context of the gate `member`: `[done kids map-local core]`, `map-local` the bunt of 3477 and `core` the
core of `+compile-scc-in` on its sample. -/
def memCtxN (dn kd F sam outC : Noun) : Noun := C dn (C kd (C (A 0) (C F (C sam outC))))

/-- `~(tap in scc)` in plain Nock. -/
theorem tapIn_nock (sc : FinMap Bell Unit) (ctx : Noun) :
    nock (C in.battery (C (FinMap.setNoun sc) ctx)) by.tap.arm = some (listN ((tapKeys sc).map Bell.toNoun)) := by
  have h := nock_of_minkR (tapInB_l2 rpLib sc ctx (A 0) [])
  rw [listNoun_listN] at h
  exact h

/-- **The body of `final` on its core** (Hoon 3647 to 3653): the roll of the gate over `~(tap in scc)` from the
sample's `[map-local cache]`, then `finKG`.  An equation of `Option Noun`: the gate `member` is any noun. -/
theorem finBody_run {outC bb : Noun} (hl2 : slot? 65535 outC = some layer2) (hbb : nock outC csiBellF = some bb)
    (sc : FinMap Bell Unit) (fb k ml ca mb mu dn kd F rs : Noun) :
    nock (C fb (C (C k (C ml ca)) (C (C mb (C mu (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC)))
        (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC)))) csiFinBody =
      (rollB (finG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) k) (tapKeys sc) (C ml ca)).bind finKG := by
  have htap := tapIn_nock sc layer2
  have hroll := roll_gate_M layer2 csiFinGate bb (C ml ca)
    (C fb (C (C k (C ml ca)) (C (C mb (C mu (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC)))
        (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC))))
    (fun x acc => finG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) k acc x)
    ((tapKeys sc).map Bell.toNoun) (fun x _ acc => finGate_run _ _ _ _ _ _ _ _ _ _)
  have hfold : ((tapKeys sc).map Bell.toNoun).foldlM
      (fun acc x => finG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) k acc x) (C ml ca) =
      rollB (finG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) k) (tapKeys sc) (C ml ca) := by
    unfold rollB
    rw [List.foldlM_map]
  rw [hfold] at hroll
  unfold csiBellF at hbb
  simp only [nock_exec] at hbb
  unfold csiFinBody csiFinRoll memCtxN at *
  generalize FinMap.setNoun sc = scN at *
  simp [nock_exec, hl2, roll.arm_at, roll_arm, in.arm_at, in_arm, in.tap.arm_at, htap, hbb, hroll, finK_run]


/-! ## The instance -/

/-- **The functions of the final pass on the pill**: the gate of its roll from the gate `member` (the battery
`csiMemBody` on the context `mc`) and what stands behind the roll.  The four functions of the fixed point are
parameters here (their formulas are in `csiFixF`, not opened yet). -/
noncomputable def classNP (mc : Noun) (mayG : Noun → Noun → Option Noun) (topG : Noun → Option Noun)
    (swG : Noun → Noun → Noun → Option Noun) (loopG : Noun → Noun → Noun → Noun → Nat → Option Noun) : ClassN where
  fin := fun keep => finG csiMemBody mc (flag keep)
  finK := finKG
  may := mayG
  top := topG
  sw := swG
  loop := loopG

end Formalization.Link

#print axioms Formalization.Link.fol3_skel
#print axioms Formalization.Link.finGate_run
#print axioms Formalization.Link.finK_run
#print axioms Formalization.Link.finKG_law
#print axioms Formalization.Link.finBody_run
