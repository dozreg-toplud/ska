import proofs.Link.Compile.OrderNock

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The `%may` roll and the start of the sweep loop, on the pill: `ClassLaws.may`

Hoon 3802 to 3811 (`desk/lib/nock-compilation.hoon`):

```hoon
=^  may=(map bell straight)  cache
  !@  dedicated-shape-pass  [~ cache]
  %+  roll  order
  |=  [b=bell m=(map bell straight) c=_cache]
  [ray cache]:(member b %may | m ~ c)
::
=/  top=(map bell need-ordered)  (~(run by may) |=(s=straight need.s))
=/  st=[any=? tick=@ud ned=@ud ran=(map bell @ud) chg=(map bell @ud)]
  [| 0 0 ~ ~]
=/  counter=@ud  0
```

The fixed point is `csiFixF = 8 csiOrderF (7 [0 1] 8 csiMayF csiMayK)` (`ClassNock.lean`), run on the subject
`fixS = [final member done kids map-local F [scc long-ska jets-hot cache] outC]`.

* **`runByM`**, `run_by_gate_M`: `+run:by` with a gate that may crash, on ANY noun (the counterpart of `any_in_gate_M`).
  With it **`csiTop_frame`**: `top` on a noun that is not known to be a map is a function of that noun alone,
  `runByM (slot? 2)`, for every tail of its subject that holds the library.
* `csiMapBuntF`: the bunt of `(map bell straight)`, which the roll's gate computes for its sample at run time
  (arm 12198 of the library on the molds `bell` and `straight`, then the mold on its bunt).  `+roll` starts from
  the bunt of the gate's sample, so the value matters: it is `~` (`csiMapBunt_compileSccContext`, by the kernel on the pill's
  core, as `csiBell_compileSccContext`).
* **`fix_run`**: the Nock of `csiFixF` on `fixS`, where the DFS returned `order`: the roll of `mayG` over `order`
  from `[~ cache]`, then `fixK` (`top`, then the trap of the sweep loop on its first core).
* **`classNF_may`** = `ClassLaws.may` of the pill, on the instance `classNF` at the model's order
  `orderM T (tapKeys sc)` (`csiOrder_run`); `classNF_may_compileSccContext`: at the pill's core, no hypothesis about the Nock.
* **`classNF_laws`**: the whole structure `ClassLaws` at the pill's core, on `classNF`, with no hypothesis about
  the Nock (the tie `hT` of the table's `calls` to the state's, and the miss).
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
open Gen.CompileScc

/-! ## `+run:by` with a gate that may crash -/

/-- **`+run:by`** (the loop of the pill's formula `by.run.loop`) on any noun, with a gate that may crash: the
empty map is itself; at a node `[[p q] l r]` the gate on `q`, then the left branch, then the right one. -/
def runByM (g : Noun → Option Noun) : Noun → Option Noun
  | Noun.atom 0 => some (A 0)
  | Noun.atom (_ + 1) => none
  | Noun.cell _ (Noun.atom _) => none
  | Noun.cell (Noun.atom _) (Noun.cell _ _) => none
  | Noun.cell (Noun.cell p q) (Noun.cell l r) =>
    (g q).bind fun q' => (runByM g l).bind fun l' => (runByM g r).bind fun r' => some (C (C p q') (C l' r'))

/-- The loop of `+run:by` with a gate that may crash. -/
theorem run_by_loop_M (B ctx fp fs fc : Noun) (g : Noun → Option Noun)
    (hg : ∀ x, nock (C fp (C x fc)) fp = g x) :
    ∀ a : Noun, nock (C by.run.loop (C by.run.battery (C (C fp (C fs fc)) (C B (C a ctx))))) by.run.loop
      = runByM g a := by
  intro a
  fun_induction runByM g a
  · nock_open by.run.loop
    simp [nock_exec]
  · nock_open by.run.loop
    simp [nock_exec]
  · nock_open by.run.loop
    simp [nock_exec]
  · nock_open by.run.loop
    simp [nock_exec]
  · rename_i p q l r ihl ihr
    nock_open by.run.loop
    simp [nock_exec, hg, ihl, ihr, Option.bind_assoc]

/-- **Slamming the gate of `+run:by` with a gate that may crash**, on any noun. -/
theorem run_by_gate_M (B ctx fp fs fc a : Noun) :
    nock (C by.run.battery (C (C fp (C fs fc)) (C B (C a ctx)))) by.run.battery
      = runByM (fun x => nock (C fp (C x fc)) fp) a := by
  nock_open by.run.battery
  simp only [nock_exec, run_by_loop_M B ctx fp fs fc (fun x => nock (C fp (C x fc)) fp) (fun _ => rfl) a]

/-- **`top` (Hoon 3808) reads its map only**: on any noun `mN` and any tail `R` of the subject with the library
at 16777215, the Nock of `csiTopF` is `+run:by` of `mN` with the head of each value. -/
theorem csiTop_frame (mN R : Noun) (hl2 : slot? 16777215 R = some layer2) :
    nock (C mN R) csiTopF = runByM (fun x => slot? 2 x) mN := by
  unfold csiTopF
  simp [nock_exec, hl2, by.arm_at, by_arm, by.run.arm_at, run_by_gate_M]

/-! ## The bunt of `(map bell straight)` -/

/-- The bunt of `(map bell straight)` as the gate of the `%may` roll computes it, on the outer context: arm 12198
of the library (`+map`) on the molds `bell` (arm 382 of the core at 31) and `straight` (arm 22 of the core at 3),
then the mold on its bunt. -/
def csiMapBuntF : Noun :=
  C (A 7) (C (C (A 8) (C (C (A 9) (C (A 12198) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6)
    (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 382) (C (A 0) (A 31))))))
      (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 22) (C (A 0) (A 3)))))))) (C (A 0) (A 2))))))))
    (C (A 9) (C (A 2) (C (A 0) (A 1)))))

/-- **The bunt of `(map bell straight)` on the core of the driver's arms is `~`.** -/
theorem csiMapBunt_compileSccContext : nock compileSccContext csiMapBuntF = some (A 0) := nock_of_evalFuel (fuel := 4000) (by kernel_rfl)

/-! ## The fixed point up to the loop -/

/-- **The subject of the fixed point**: `[final member done kids map-local F [scc long-ska jets-hot cache] outC]`. -/
def fixS (FIN MEM dn kd ml F scN lsN jhN cN outC : Noun) : Noun :=
  C FIN (C MEM (C dn (C kd (C ml (C F (C (C scN (C lsN (C jhN cN))) outC))))))

/-- The roll of the gate of `%may` leaves a pair. -/
theorem rollB_may_shape (mb mc : Noun) : ∀ (l : List Bell) (m c p : Noun),
    rollB (mayG mb mc) l (C m c) = some p → ∃ m' c', p = C m' c'
  | [], m, c, p, h => by
    have h' : some (C m c) = some p := h
    cases h'
    exact ⟨m, c, rfl⟩
  | b :: l, m, c, p, hp => by
    unfold rollB at hp
    simp only [List.foldlM_cons, Option.bind_eq_bind] at hp
    obtain ⟨a, ha, hp'⟩ := Option.bind_eq_some_iff.mp hp
    simp only [mayG] at ha
    obtain ⟨r, -, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨x, -, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨y, -, ha⟩ := Option.bind_eq_some_iff.mp ha
    cases ha
    exact rollB_may_shape mb mc l x y p hp'

/-- **Behind the `%may` roll** (Hoon 3807 to 3811), on its product `[may cache]`: `top` of `may`, then the trap of
the sweep loop on its first core (`counter = 0`, `st = [| 0 0 ~ ~]`, the cache of the roll). -/
noncomputable def fixK (ordN FIN MEM dn kd ml F scN lsN jhN outC : Noun) : Noun → Option Noun
  | Noun.cell m c => (runByM (fun x => slot? 2 x) m).bind fun t =>
      nock (loopLC csiLoopBody (A 0) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (A 0))))) t m ordN FIN MEM dn kd ml F scN
        lsN jhN c outC) csiLoopBody
  | Noun.atom _ => none

/-- **The fixed point up to the loop**: where the DFS returned `ord`, the Nock of `csiFixF` is the roll of the
gate of `%may` (`mayG` of the gate `member`) over `ord` from `[~ cache]`, then `fixK`. -/
theorem fix_run {outC bb : Noun} (hl2 : slot? 65535 outC = some layer2) (hbb : nock outC csiBellF = some bb)
    (hmb : nock outC csiMapBuntF = some (A 0)) (ord : List Bell)
    (FIN mb mu mcx dn kd ml F scN lsN jhN cN : Noun)
    (hord : nock (fixS FIN (C mb (C mu mcx)) dn kd ml F scN lsN jhN cN outC) csiOrderF =
      some (listN (ord.map Bell.toNoun))) :
    nock (fixS FIN (C mb (C mu mcx)) dn kd ml F scN lsN jhN cN outC) csiFixF =
      (rollB (mayG mb mcx) ord (C (A 0) cN)).bind
        (fixK (listN (ord.map Bell.toNoun)) FIN (C mb (C mu mcx)) dn kd ml F scN lsN jhN outC) := by
  have hroll := roll_gate_M layer2 csiMayGate bb (C (A 0) cN)
    (C (listN (ord.map Bell.toNoun)) (fixS FIN (C mb (C mu mcx)) dn kd ml F scN lsN jhN cN outC))
    (fun x acc => mayG mb mcx acc x) (ord.map Bell.toNoun)
    (fun x _ acc => csiMayGate_run (listN (ord.map Bell.toNoun)) FIN mb mu mcx
      (C dn (C kd (C ml (C F (C (C scN (C lsN (C jhN cN))) outC))))) x acc)
  have hfold : ((ord.map Bell.toNoun).foldlM (fun acc x => mayG mb mcx acc x) (C (A 0) cN)) =
      rollB (mayG mb mcx) ord (C (A 0) cN) := by
    unfold rollB
    rw [List.foldlM_map]
  rw [hfold] at hroll
  unfold csiBellF at hbb
  unfold csiMapBuntF at hmb
  simp only [nock_exec, hl2] at hbb hmb
  unfold fixS at *
  unfold csiFixF
  simp only [nock_exec, hord]
  unfold csiMayF
  simp only [nock_exec, hl2, roll.arm_at, roll_arm, hbb, hmb, hroll]
  cases hr : rollB (mayG mb mcx) ord (C (A 0) cN) with
  | none => simp
  | some p =>
    obtain ⟨m, c, rfl⟩ := rollB_may_shape mb mcx ord (A 0) cN p hr
    unfold csiMayK
    simp [nock_exec, csiTop_frame, hl2, fixK, loopLC]

/-! ## `ClassLaws.may` -/

/-- **`ClassLaws.may` of the pill** (Hoon 3762 to 3811): at a miss, the Nock of `+compile-scc-in` on a class that
is not alone is the roll of the gate of `%may` over the DFS order from `[~ cache]`, then `mayK` (`top`, the
loop).  The order is the model's `orderM` at a table whose `calls` are the state's (`hT`). -/
theorem classNF_may {outC bb : Noun} (hl2 : slot? 65535 outC = some layer2) (hbb : nock outC csiBellF = some bb)
    (hmb : nock outC csiMapBuntF = some (A 0))
    (L : LongB FinMap) (T : Drv.Tab) (hT : ∀ b, T.calls b = tapKeys (callsAt L b)) (sc : FinMap Bell Unit)
    (codeN jetsN jhN : Noun) (c : CacheX)
    (hmiss : ((tapKeys sc).all fun p => Treap.has c.nary p) = false) (hal : Drv.alone T (tapKeys sc) = false) :
    nock (C formula3 (C (csiSamN L sc codeN jetsN jhN c) outC)) formula3 =
      (rollB (classNF L T sc codeN jetsN jhN outC c ((orderM T (tapKeys sc)).getD [])).may
          ((orderM T (tapKeys sc)).getD []) (C (A 0) (Frame.cacheNoun c))).bind
        (classNF L T sc codeN jetsN jhN outC c ((orderM T (tapKeys sc)).getD [])).mayK := by
  conv => lhs; arg 2; rw [fol3_skel]
  rw [csi_miss_run hl2 L T hT sc formula3 codeN jetsN jhN c hmiss, ite_eq_right (by rw [hal]; decide)]
  have hS0 : slot? 8388607 (fixS (C csiFinBody (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))
      (C (C csiMemBody (C csiMemBunt (memCtxP L T sc formula3 codeN jetsN jhN outC c)))
        (memCtxP L T sc formula3 codeN jetsN jhN outC c))))
      (C csiMemBody (C csiMemBunt (memCtxP L T sc formula3 codeN jetsN jhN outC c)))
      (flag (Drv.alone T (tapKeys sc))) (jugN (kidsJ L sc)) (A 0) formula3 (FinMap.setNoun sc)
      (C codeN (C jetsN (callsNoun L))) jhN (Frame.cacheNoun c) outC) = some layer2 := by
    simp [fixS, nock_exec, hl2]
  have hord := csiOrder_run hS0 L T hT sc (by simp [fixS, nock_exec]) (by simp [fixS, nock_exec])
  rw [show bellsN ((orderM T (tapKeys sc)).getD []) = listN (((orderM T (tapKeys sc)).getD []).map Bell.toNoun)
    from listNoun_listN _ _] at hord
  have h := fix_run hl2 hbb hmb ((orderM T (tapKeys sc)).getD [])
    (C csiFinBody (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))
      (C (C csiMemBody (C csiMemBunt (memCtxP L T sc formula3 codeN jetsN jhN outC c)))
        (memCtxP L T sc formula3 codeN jetsN jhN outC c))))
    csiMemBody csiMemBunt (memCtxP L T sc formula3 codeN jetsN jhN outC c)
    (flag (Drv.alone T (tapKeys sc))) (jugN (kidsJ L sc)) (A 0) formula3 (FinMap.setNoun sc)
    (C codeN (C jetsN (callsNoun L))) jhN (Frame.cacheNoun c) hord
  refine Eq.trans ?_ (h.trans (congrArg (Option.bind _) (funext fun p => ?_)))
  · rfl
  · rcases p with n | ⟨m, c'⟩
    · rfl
    · show (runByM (fun x => slot? 2 x) m).bind _ = (nock (C m (topR outC)) csiTopF).bind _
      rw [csiTop_frame m (topR outC) (by simp [topR, nock_exec, hl2])]
      rfl

/-- **`ClassLaws.may` at the pill's core**: no hypothesis about the Nock is left. -/
theorem classNF_may_compileSccContext (L : LongB FinMap) (T : Drv.Tab) (hT : ∀ b, T.calls b = tapKeys (callsAt L b))
    (sc : FinMap Bell Unit) (codeN jetsN jhN : Noun) (c : CacheX)
    (hmiss : ((tapKeys sc).all fun p => Treap.has c.nary p) = false) (hal : Drv.alone T (tapKeys sc) = false) :
    nock (C formula3 (C (csiSamN L sc codeN jetsN jhN c) compileSccContext)) formula3 =
      (rollB (classNF L T sc codeN jetsN jhN compileSccContext c ((orderM T (tapKeys sc)).getD [])).may
          ((orderM T (tapKeys sc)).getD []) (C (A 0) (Frame.cacheNoun c))).bind
        (classNF L T sc codeN jetsN jhN compileSccContext c ((orderM T (tapKeys sc)).getD [])).mayK :=
  classNF_may compileSccContext_layer2 csiBell_compileSccContext csiMapBunt_compileSccContext L T hT sc codeN jetsN jhN c hmiss hal

/-- **ALL the equations `ClassLaws` at the pill's core**, on the instance `classNF` at the model's order: of the
compile of the class `sc` from the cache `c` at a miss, with no hypothesis about the Nock.  `alone` and `finK` are
`csi_alone` and `finKG_law` (`classNF` has the final pass of `classNX`), `top` and `loop` are `classNF_top`,
`classNF_loop_compileSccContext`, `may` is `classNF_may_compileSccContext`. -/
theorem classNF_laws (L : LongB FinMap) (T : Drv.Tab) (hT : ∀ b, T.calls b = tapKeys (callsAt L b))
    (sc : FinMap Bell Unit) (codeN jetsN jhN : Noun) (c : CacheX)
    (hmiss : ((tapKeys sc).all fun p => Treap.has c.nary p) = false) :
    ClassLaws (classNF L T sc codeN jetsN jhN compileSccContext c ((orderM T (tapKeys sc)).getD []))
      (nock (C formula3 (C (csiSamN L sc codeN jetsN jhN c) compileSccContext)) formula3) (Frame.cacheNoun c)
      (Drv.alone T (tapKeys sc)) (tapKeys sc) ((orderM T (tapKeys sc)).getD []) where
  alone := fun hal => csi_alone compileSccContext_layer2 csiBell_compileSccContext L T hT sc codeN jetsN jhN c hmiss hal
  may := fun hal => classNF_may_compileSccContext L T hT sc codeN jetsN jhN c hmiss hal
  top := fun m => classNF_top compileSccContext_layer2 L T sc codeN jetsN jhN c _ m
  loop := fun mayN topN stN mN cN k => classNF_loop_compileSccContext L T sc codeN jetsN jhN c _ mayN topN stN mN cN k
  finK := fun m c' => finKG_law m c'

end Formalization.Link
