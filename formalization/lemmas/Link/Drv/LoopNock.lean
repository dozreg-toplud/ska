import lemmas.Link.Drv.SwGate

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The sweep loop of `+compile-scc-in` on the pill: `ClassLaws.loop` and `ClassLaws.top` (track DRV, run seven)

Hoon 3725 to 3762 (`desk/lib/nock-compilation.hoon`):

```hoon
|-  ^+  [map-local cache]
=*  sweep-loop  $
=/  res  (roll order |=([b=bell st=_st m=_map-local c=_cache] ..))     ::  csiSwRoll, gate csiSwGate
?.  any.st.res  (final & map-local cache)                              ::  csiLoopFin
%-  (print-comp 0 |.(leaf+"[fixpoint-compilation {(scow %ud counter)}]"))
%=  sweep-loop  st  st.res(any |)  map-local  m.res  cache  c.res  counter  +(counter)  ==   ::  csiLoopAgain
```

The trap's formula is `csiLoopBody` (`ClassNock.lean`), its core is `loopLC`: `[battery counter st top may order
final member done kids map-local F [scc long-ska jets-hot cache] outC]`.

* **`loop_run`**: one turn of the loop on its core, for any battery `lb`, as an equation of `Option Noun`: the
  roll of `swG` over `order` from `[st map-local cache]` (`roll_gate_M` with `swGate_run`), then on the product
  `[[any st'] m c]`: `any` yes, the trap again (its own battery on the core with `counter + 1`, `st'(any |)`,
  `m`, `c`); `any` no, the body of `final` on `[& map-local cache]` of THIS turn (`finBody_run`).
  `print-comp` (Hoon 107) is `!@  comp-verb  same  ..` and `comp-verb` is not defined (Hoon 100 is a comment), so
  `!@` takes its first branch: the gate's formula is `[9 97710 0 511]`, the arm `+same` of the library, the trap
  with the message is never run, and the slam of `same` on the turn again is that turn.  What the walk reads of
  the outer context for it: the gate at axis 1022 with that formula, and the arm `+same` (`hpr`, `hK`, `hsm`;
  at the pill's core `drvK` they are `drvK_print`, `drvK_printK`, `drvK_same`, by the kernel).
* The roll's product always has the shape `[_ _ _]` (`rollB_sw_shape`): `ClassN.swK` returns nothing on any other
  noun, while the Nock's branch of `final` does not read `m.res`, `c.res`.
* **`classNF`**: the six functions with the four of the fixed point REAL: `may := mayG` of the gate `member`,
  `top := csiTopF` on the map, `sw := swG`, `loop :=` the Nock of the trap on its core, at a DFS order `ord`
  given as a list of bells (its tie to the Nock's own DFS is Finding B, not paid here).
* **`classNF_loop`** = `ClassLaws.loop` and **`classNF_top`** = `ClassLaws.top` of the pill's formula.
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

/-! ## The shape of the accumulator of the sweep's roll -/

/-- What returns has the shape `[st m c]`. -/
def Sh3 (o : Option Noun) : Prop := ∀ p, o = some p → ∃ s m c, p = C s (C m c)

theorem sh3_none : Sh3 none := fun p h => by cases h

theorem sh3_some (s m c : Noun) : Sh3 (some (C s (C m c))) := fun p h => ⟨s, m, c, (Option.some.inj h).symm⟩

theorem sh3_bind {x : Option Noun} {f : Noun → Option Noun} (h : ∀ a, Sh3 (f a)) : Sh3 (x.bind f) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.mp hp
  exact h a p ha

theorem sh3_cond3 {t : Noun} {y n : Option Noun} (hy : Sh3 y) (hn : Sh3 n) : Sh3 (cond3 t y n) := by
  rcases t with (_ | _ | k) | ⟨a, b⟩
  · exact hy
  · exact hn
  · exact sh3_none
  · exact sh3_none

theorem sh3_ite {c : Prop} [Decidable c] {y n : Option Noun} (hy : Sh3 y) (hn : Sh3 n) :
    Sh3 (if c then y else n) := by
  split <;> assumption

/-- **The gate of the sweep's roll keeps the shape of the accumulator**: on `[st m c]` it returns `[st m c]`
itself or `[[& t ..] ray cache]`. -/
theorem swG_shape {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (mb mc kdN topN s m c b : Noun) :
    Sh3 (swG mb mc kdN topN outC (C s (C m c)) b) := by
  have hl1 : slot? 131071 outC = some layer1 := slot?_right (k := 65535) (x := layer2.battery) hl2
  unfold swG swLC
  rw [csiSwGate_skel]
  unfold csiSwGateL csiSwDirty csiSwYes csiSwMemF csiSwNeeF csiSwOutF
  simp [nock_exec, hl2, hl1, by.arm_at, in.arm_at, ju.arm_at, gte.arm_at, by.get.arm_at, by.gut.arm_at,
    by.put.arm_at, by.got.arm_at, in.any.arm_at, ju.get.arm_at, swAny_arm, any_in_gate_M, pick_bind, cond3_eqCode,
    nock_ite, Option.bind_assoc, csiSwAnyGate]
  repeat' (first
    | exact sh3_none
    | exact sh3_some _ _ _
    | (apply sh3_bind; intro _)
    | apply sh3_cond3
    | apply sh3_ite)

theorem rollB_sw_shape {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (mb mc kdN topN : Noun) :
    ∀ (l : List Bell) (s m c : Noun), Sh3 (rollB (swG mb mc kdN topN outC) l (C s (C m c)))
  | [], s, m, c => sh3_some s m c
  | b :: l, s, m, c => by
    intro p hp
    unfold rollB at hp
    simp only [List.foldlM_cons, Option.bind_eq_bind] at hp
    obtain ⟨a, ha, hp'⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨s', m', c', rfl⟩ := swG_shape hl2 mb mc kdN topN s m c b.toNoun a ha
    exact rollB_sw_shape hl2 mb mc kdN topN l s' m' c' p hp'

/-! ## The call of `print-comp` -/

noncomputable section PrintParts

/-- The part at axis 144115188071641021 of `fol3` (106 cells), kept whole. -/
noncomputable def csiPrintTrap : Noun := (slot? 144115188071641021 fol3).getD (A 0)

/-- The part at axis 35184372087802 of `fol3`. -/
def csiPrintL : Noun :=
  (C (A 8) (C (C (A 0) (A 16777214)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) csiPrintTrap) (C (A 0) (A 1))))))) (C (A 0) (A 2))))))))


end PrintParts

/-- **The formula of the call of `print-comp` is its skeleton**: the kernel's check. -/
theorem csiPrintF_skel : csiPrintF = csiPrintL := by kernel_rfl

/-- The formula of the gate `print-comp` (Hoon 105 to 108) with `comp-verb` not defined: the arm `+same`. -/
def printBat : Noun := C (A 9) (C (A 97710) (C (A 0) (A 511)))

/-- The arm `+same` of the library (`|*(* +<)`). -/
def sameArm : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 0) (A 6))) (C (A 0) (A 1))))

/-! ## One turn of the loop -/

/-- **The core of the sweep loop**: `[battery counter st top may order final member done kids map-local F [scc
long-ska jets-hot cache] outC]`. -/
def loopLC (lb cnt stN topN mayN ordN finN memN dnN kdN mlN F scN lsN jhN caN outC : Noun) : Noun :=
  (C lb (C cnt (C stN (C topN (C mayN (C ordN (C finN (C memN (C dnN (C kdN (C mlN (C F (C (C scN (C lsN (C jhN caN))) outC)))))))))))))

/-- Behind the roll of a sweep, on its product `[[any st] m c]`: the turn again, or `final`. -/
def loopK (again : Noun → Noun → Noun → Option Noun) (fin : Option Noun) : Noun → Option Noun
  | Noun.cell (Noun.cell any st) (Noun.cell m c) => cond3 any (again st m c) fin
  | _ => none

theorem bind_some_id (x : Option Noun) : (x.bind fun v => some v) = x := by cases x <;> rfl

/-- **One turn of the sweep loop on its core** (Hoon 3729 to 3762), for any battery of the trap. -/
theorem loop_run {outC bb ps pc K : Noun} (hl2 : slot? 65535 outC = some layer2)
    (hbb : nock outC csiBellF = some bb)
    (hpr : slot? 1022 outC = some (C printBat (C ps pc))) (hK : slot? 127 pc = some K)
    (hsm : slot? 97710 K = some sameArm)
    (sc : FinMap Bell Unit) (ord : List Bell) (k : Nat)
    (lb stN topN mayN fsam mb mu dn kd mN F rs lsN jhN cN : Noun) :
    nock (loopLC lb (A k) stN topN mayN (listN (ord.map Bell.toNoun)) (C csiFinBody (C fsam (C (C mb (C mu (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC))) (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC)))) (C mb (C mu (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC))) dn kd mN F (FinMap.setNoun sc) lsN jhN cN outC) csiLoopBody =
      (rollB (swG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) kd topN outC) ord (C stN (C mN cN))).bind
        (loopK (fun st m c => nock (loopLC lb (A (k + 1)) (C (A 1) st) topN mayN (listN (ord.map Bell.toNoun)) (C csiFinBody (C fsam (C (C mb (C mu (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC))) (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC)))) (C mb (C mu (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC))) dn kd m F (FinMap.setNoun sc) lsN jhN c outC) lb)
          ((rollB (finG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) (A 0)) (tapKeys sc) (C mN cN)).bind finKG)) := by
  have hroll := roll_gate_M layer2 csiSwGate bb (C stN (C mN cN)) (loopLC lb (A k) stN topN mayN (listN (ord.map Bell.toNoun)) (C csiFinBody (C fsam (C (C mb (C mu (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC))) (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC)))) (C mb (C mu (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC))) dn kd mN F (FinMap.setNoun sc) lsN jhN cN outC)
    (fun x acc => swG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) kd topN outC acc x) (ord.map Bell.toNoun)
    (fun x _ acc => swGate_run hl2 csiSwGate lb (A k) stN topN mayN (listN (ord.map Bell.toNoun)) (C csiFinBody (C fsam (C (C mb (C mu (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC))) (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC)))) mb mu
      (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) dn kd mN F (C (FinMap.setNoun sc) (C lsN (C jhN cN))) x acc)
  have hfold : ((ord.map Bell.toNoun).foldlM (fun acc x => swG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) kd topN outC acc x) (C stN (C mN cN))) =
      rollB (swG mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) kd topN outC) ord (C stN (C mN cN)) := by
    unfold rollB
    rw [List.foldlM_map]
  rw [hfold] at hroll
  have hsh := rollB_sw_shape hl2 mb (memCtxN dn kd F (C (FinMap.setNoun sc) rs) outC) kd topN ord stN mN cN
  have hfin := finBody_run hl2 hbb sc csiFinBody (A 0) mN cN mb mu dn kd F rs
  unfold csiBellF at hbb
  simp only [nock_exec] at hbb
  unfold loopLC at hroll ⊢
  unfold memCtxN at *
  conv => lhs; arg 2; unfold csiLoopBody
  unfold csiSwRoll
  generalize FinMap.setNoun sc = scN at *
  simp only [nock_exec, hl2, roll.arm_at, roll_arm, hbb, hroll]
  cases hr : rollB (swG mb (C dn (C kd (C (A 0) (C F (C (C scN rs) outC))))) kd topN outC) ord (C stN (C mN cN)) with
  | none => simp
  | some p =>
    obtain ⟨s, m, c, rfl⟩ := hsh p hr
    rcases s with n | ⟨any, st⟩
    · simp [nock_exec, loopK]
    · unfold csiLoopAgain csiLoopFin
      rw [csiPrintF_skel]
      unfold csiPrintL
      simp [nock_exec, pick_bind, hfin, hpr, hK, hsm, printBat, sameArm, loopK, Option.bind_assoc, bind_some_id]

/-! ## The instance with the fixed point's functions -/

/-- The tail of the subject of `top` with only what `top` reads: the outer context (the library). -/
def topR (outC : Noun) : Noun :=
  (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) outC))))))))

/-- **The six functions at the compile of the class `sc` from the cache `c`, with the DFS order `ord`**: the
final pass as in `classNX`; the `%may` gate and the gate of a sweep from the gate `member` on its context of the
entry; `top` the pill's formula on the map; the loop the pill's trap on its core. -/
noncomputable def classNF (L : LongB FinMap) (T : Drv.Tab) (sc : FinMap Bell Unit) (codeN jetsN jhN outC : Noun)
    (c : CacheX) (ord : List Bell) : ClassN :=
  classNP (memCtxP L T sc fol3 codeN jetsN jhN outC c)
    (mayG csiMemBody (memCtxP L T sc fol3 codeN jetsN jhN outC c))
    (fun mN => nock (C mN (topR outC)) csiTopF)
    (fun _ topN => swG csiMemBody (memCtxP L T sc fol3 codeN jetsN jhN outC c) (jugN (kidsJ L sc)) topN outC)
    (fun mayN topN stN mN cN k => nock (loopLC csiLoopBody (A k) stN topN mayN (listN (ord.map Bell.toNoun)) (C csiFinBody (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) (C (C csiMemBody (C csiMemBunt (memCtxP L T sc fol3 codeN jetsN jhN outC c))) (memCtxP L T sc fol3 codeN jetsN jhN outC c)))) (C csiMemBody (C csiMemBunt (memCtxP L T sc fol3 codeN jetsN jhN outC c))) (flag (Drv.alone T (tapKeys sc))) (jugN (kidsJ L sc)) mN fol3 (FinMap.setNoun sc) (C codeN (C jetsN (callsNoun L))) jhN cN outC) csiLoopBody)

theorem classNF_fin (L : LongB FinMap) (T : Drv.Tab) (sc : FinMap Bell Unit) (codeN jetsN jhN outC : Noun)
    (c : CacheX) (ord : List Bell) :
    (classNF L T sc codeN jetsN jhN outC c ord).fin = (classNX L T sc codeN jetsN jhN outC c).fin ∧
      (classNF L T sc codeN jetsN jhN outC c ord).finK = (classNX L T sc codeN jetsN jhN outC c).finK :=
  ⟨rfl, rfl⟩

theorem cond3_ite (t : Noun) (y n : Option Noun) :
    cond3 t y n = if t = A 0 then y else if t = A 1 then n else none := by
  rcases t with (_ | _ | k) | ⟨a, b⟩ <;> simp [cond3]

/-- **`ClassLaws.loop` of the pill** (Hoon 3729 to 3762): one turn of the loop is the roll of the gate of a sweep
over the order, then `swK`. -/
theorem classNF_loop {outC bb ps pc K : Noun} (hl2 : slot? 65535 outC = some layer2)
    (hbb : nock outC csiBellF = some bb)
    (hpr : slot? 1022 outC = some (C printBat (C ps pc))) (hK : slot? 127 pc = some K)
    (hsm : slot? 97710 K = some sameArm)
    (L : LongB FinMap) (T : Drv.Tab) (sc : FinMap Bell Unit) (codeN jetsN jhN : Noun) (c : CacheX)
    (ord : List Bell) (mayN topN stN mN cN : Noun) (k : Nat) :
    (classNF L T sc codeN jetsN jhN outC c ord).loop mayN topN stN mN cN k =
      (rollB ((classNF L T sc codeN jetsN jhN outC c ord).sw mayN topN) ord (C stN (C mN cN))).bind
        ((classNF L T sc codeN jetsN jhN outC c ord).swK (tapKeys sc) mayN topN mN cN k) := by
  have h := loop_run hl2 hbb hpr hK hsm sc ord k csiLoopBody stN topN mayN (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) csiMemBody csiMemBunt
    (flag (Drv.alone T (tapKeys sc))) (jugN (kidsJ L sc)) mN fol3
    (C (C codeN (C jetsN (callsNoun L))) (C jhN (Frame.cacheNoun c))) (C codeN (C jetsN (callsNoun L))) jhN cN
  refine h.trans (congrArg (Option.bind _) (funext fun p => ?_))
  rcases p with n | ⟨n | ⟨any, st⟩, n | ⟨m, c'⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · show cond3 any _ _ = _
    rw [cond3_ite]
    rfl

/-- **`ClassLaws.top` of the pill** (Hoon 3720): the needs of the entries. -/
theorem classNF_top {outC : Noun} (hl2 : slot? 65535 outC = some layer2)
    (L : LongB FinMap) (T : Drv.Tab) (sc : FinMap Bell Unit) (codeN jetsN jhN : Noun) (c : CacheX)
    (ord : List Bell) (m : FinMap Bell (Straight TM)) : ∃ tm : FinMap Bell NeedOrd,
    (∀ a, Treap.get tm a = (Treap.get m a).map (·.need)) ∧
    (classNF L T sc codeN jetsN jhN outC c ord).top (mapN m) = some (FinMap.toNoun NeedOrd.toNoun tm) :=
  ⟨needsOf m, needsOf_get m, csiTop_run m (topR outC) (by simp [topR, nock_exec, hl2])⟩

/-! ## At the pill's core -/

/-- The sample and the context of the gate `print-comp` on the core of the driver's arms, and the core that
holds the arm `+same`. -/
noncomputable def drvPrintSam : Noun := (slot? 4090 drvK).getD (A 0)

noncomputable def drvPrintCtx : Noun := (slot? 4091 drvK).getD (A 0)

noncomputable def drvSameCore : Noun := (slot? 261887 drvK).getD (A 0)

theorem drvK_print : slot? 1022 drvK = some (C printBat (C drvPrintSam drvPrintCtx)) := by kernel_rfl

theorem drvK_printK : slot? 127 drvPrintCtx = some drvSameCore := by kernel_rfl

theorem drvK_same : slot? 97710 drvSameCore = some sameArm := by kernel_rfl

/-- **`ClassLaws.loop` at the pill's core**: no hypothesis about the Nock is left. -/
theorem classNF_loop_drvK (L : LongB FinMap) (T : Drv.Tab) (sc : FinMap Bell Unit) (codeN jetsN jhN : Noun)
    (c : CacheX) (ord : List Bell) (mayN topN stN mN cN : Noun) (k : Nat) :
    (classNF L T sc codeN jetsN jhN drvK c ord).loop mayN topN stN mN cN k =
      (rollB ((classNF L T sc codeN jetsN jhN drvK c ord).sw mayN topN) ord (C stN (C mN cN))).bind
        ((classNF L T sc codeN jetsN jhN drvK c ord).swK (tapKeys sc) mayN topN mN cN k) :=
  classNF_loop drvK_l2 csiBell_drvK drvK_print drvK_printK drvK_same L T sc codeN jetsN jhN c ord mayN topN stN mN
    cN k

end Formalization.Link

#print axioms Formalization.Link.swG_shape
#print axioms Formalization.Link.loop_run
#print axioms Formalization.Link.classNF_loop
#print axioms Formalization.Link.classNF_top
#print axioms Formalization.Link.classNF_loop_drvK
