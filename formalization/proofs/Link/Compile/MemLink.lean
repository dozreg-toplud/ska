import proofs.Link.Compile.MemNock

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The member step at the pill's core: the arms resolved

`memDone_run` (`MemNock.lean`) takes every callee of `member` as three hypotheses in plain `nock`: the arm's formula
in its core, the gate that the arm builds, the product of the gate on the sample that `member` hands it.  Here
the first two are proved at the pill's core `compileSccContext` (`CompileScc.lean`), by the kernel:

* the five arms on the core of `+compile-scc-in`'s gate: `comp` (1398, a gate with no hint), `+inlined` (1526),
  `+bake-need` (48826), `+need-to-ordered` (44780) (three gates under a `%fast` hint), `+sure-of` (11194, no hint);
* `comp` (Hoon 4551 to 4559) is run by hand: its gate's formula is `8 [1 bunt-of-gen] [1 battery] 0 1`, so its
  product on any sample `sam` is the door `[memBat memGenB compGate sam compileSccContext]`, with `memBat` the battery
  `armtab.«s6/comp/$».bat`;
* the arms of the door: `+run` (12287), `+collapse-shape` (6134), `+coerce-lazy` (24062), `+add-ops` (382459),
  `+to-straight` (764894) are gates under a `%fast` hint; `+soft-done` (5628) is not a gate, `member` runs its
  formula on the door.

What stays in `memDone_compileSccContext` is, per callee, the ONE hypothesis that its link gives: the product of its formula on
the sample of `member`. -/

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Formalization.Link.Gen.CompileScc

/-- The head of a cell, by axis. -/
theorem slot2_cons (h t : Noun) : slot? 2 (C h t) = some h := by
  simp [slot?, axisPath, axisPathFuel, slotAtPath]

noncomputable section ArmParts

/-- The bunt of the sample in an arm `7 [8 [1 bunt] [1 body] 0 1] 11 [%fast 1 clue] 0 1`. -/
def fastBunt (a : Noun) : Noun := (slot? 53 a).getD (A 0)
/-- The body of the gate in such an arm. -/
def fastBody (a : Noun) : Noun := (slot? 109 a).getD (A 0)
/-- The bunt of the sample in an arm `8 [1 bunt] [1 body] 0 1`. -/
def plainBunt (a : Noun) : Noun := (slot? 13 a).getD (A 0)
/-- The body of the gate in such an arm. -/
def plainBody (a : Noun) : Noun := (slot? 29 a).getD (A 0)

end ArmParts

/-- An arm that builds a gate under a `%fast` hint with a constant clue. -/
def FastArm (a : Noun) : Prop :=
  a = C (A 7) (C (C (A 8) (C (C (A 1) (fastBunt a)) (C (C (A 1) (fastBody a)) (C (A 0) (A 1)))))
    (C (A 11) (C (C (A 0x74736166) (C (A 1) ((slot? 123 a).getD (A 0)))) (C (A 0) (A 1)))))

/-- An arm that builds a gate (or a door), with no hint. -/
def PlainArm (a : Noun) : Prop :=
  a = C (A 8) (C (C (A 1) (plainBunt a)) (C (C (A 1) (plainBody a)) (C (A 0) (A 1))))

theorem fastArm_nock {a : Noun} (h : FastArm a) (d : Noun) : nock d a = some (C (fastBody a) (C (fastBunt a) d)) := by
  have e := gateArm_nock (fastBunt a) (fastBody a) ((slot? 123 a).getD (A 0)) d
  unfold FastArm at h
  rw [← h] at e
  exact e

theorem plainArm_nock {a : Noun} (h : PlainArm a) (d : Noun) :
    nock d a = some (C (plainBody a) (C (plainBunt a) d)) := by
  have e : nock d (C (A 8) (C (C (A 1) (plainBunt a)) (C (C (A 1) (plainBody a)) (C (A 0) (A 1))))) =
      some (C (plainBody a) (C (plainBunt a) d)) := by
    generalize plainBunt a = u
    generalize plainBody a = v
    simp [nock_exec]
  unfold PlainArm at h
  rw [← h] at e
  exact e

/-! ## The five arms on the core of `+compile-scc-in`'s gate -/

theorem compileSccContext_comp : slot? 22494 compileSccContext = some armtab.«s6/comp».arm := by kernel_rfl
theorem compileSccContext_inl : slot? 1526 compileSccContext = some armtab.«s6/inlined».arm := by kernel_rfl
theorem compileSccContext_bak : slot? 195322 compileSccContext = some armtab.«s6/bake-need».arm := by kernel_rfl
theorem compileSccContext_nto : slot? 22484 compileSccContext = some armtab.«s6/need-to-ordered».arm := by kernel_rfl
theorem compileSccContext_sur : slot? 179962 compileSccContext = some armtab.«s6/sure-of».arm := by kernel_rfl

theorem compArm_plain : PlainArm armtab.«s6/comp».arm := by unfold PlainArm plainBunt plainBody; kernel_rfl
theorem inlArm_fast : FastArm armtab.«s6/inlined».arm := by unfold FastArm fastBunt fastBody; kernel_rfl
theorem bakArm_fast : FastArm armtab.«s6/bake-need».arm := by unfold FastArm fastBunt fastBody; kernel_rfl
theorem ntoArm_fast : FastArm armtab.«s6/need-to-ordered».arm := by unfold FastArm fastBunt fastBody; kernel_rfl
theorem surArm_plain : PlainArm armtab.«s6/sure-of».arm := by unfold PlainArm plainBunt plainBody; kernel_rfl

/-! ## The door that `comp` makes -/

noncomputable section DoorParts

/-- The formula of the gate `comp` (Hoon 4551 to 4559): it pushes the bunt of `gen` and the battery of the door. -/
def compGate : Noun := plainBody armtab.«s6/comp».arm
/-- The battery of the door `comp` makes. -/
def memBat : Noun := armtab.«s6/comp/$».bat
/-- The bunt of `gen` in the door. -/
def memGenB : Noun := plainBunt compGate
/-- An arm of the door, by its axis in the battery. -/
def doorArm (n : Nat) : Noun := (slot? n memBat).getD (A 0)

end DoorParts

theorem compGate_plain : PlainArm compGate := by unfold PlainArm plainBunt plainBody compGate plainBody; kernel_rfl
theorem compGate_bat : plainBody compGate = memBat := by unfold plainBody compGate plainBody memBat; kernel_rfl

/-- **`comp` builds the door** on any sample and any core. -/
theorem compGate_run (sam d : Noun) :
    nock (C compGate (C sam d)) compGate = some (C memBat (C memGenB (C compGate (C sam d)))) := by
  have h := plainArm_nock compGate_plain (C compGate (C sam d))
  rw [compGate_bat] at h
  exact h

/-! ## The arms of the door -/

theorem doorArm_get (n : Nat) (h : (slot? n memBat).isSome = true) : slot? n memBat = some (doorArm n) := by
  unfold doorArm
  cases e : slot? n memBat with
  | none => rw [e] at h; cases h
  | some v => rfl

theorem door_run_at (x : Noun) : slot? 12287 (C memBat x) = some (doorArm 8191) :=
  (slot_part (slot2_cons memBat x) (by rfl) (by rfl) (by rfl)).symm.trans (doorArm_get 8191 (by unfold memBat; kernel_rfl))
theorem door_col_at (x : Noun) : slot? 6134 (C memBat x) = some (doorArm 4086) :=
  (slot_part (slot2_cons memBat x) (by rfl) (by rfl) (by rfl)).symm.trans (doorArm_get 4086 (by unfold memBat; kernel_rfl))
theorem door_cl_at (x : Noun) : slot? 24062 (C memBat x) = some (doorArm 15870) :=
  (slot_part (slot2_cons memBat x) (by rfl) (by rfl) (by rfl)).symm.trans (doorArm_get 15870 (by unfold memBat; kernel_rfl))
theorem door_sd_at (x : Noun) : slot? 5628 (C memBat x) = some (doorArm 3580) :=
  (slot_part (slot2_cons memBat x) (by rfl) (by rfl) (by rfl)).symm.trans (doorArm_get 3580 (by unfold memBat; kernel_rfl))
theorem door_ao_at (x : Noun) : slot? 382459 (C memBat x) = some (doorArm 251387) :=
  (slot_part (slot2_cons memBat x) (by rfl) (by rfl) (by rfl)).symm.trans (doorArm_get 251387 (by unfold memBat; kernel_rfl))
theorem door_ts_at (x : Noun) : slot? 764894 (C memBat x) = some (doorArm 502750) :=
  (slot_part (slot2_cons memBat x) (by rfl) (by rfl) (by rfl)).symm.trans (doorArm_get 502750 (by unfold memBat; kernel_rfl))

theorem door_run_fast : FastArm (doorArm 8191) := by unfold FastArm fastBunt fastBody doorArm memBat; kernel_rfl
theorem door_col_fast : FastArm (doorArm 4086) := by unfold FastArm fastBunt fastBody doorArm memBat; kernel_rfl
theorem door_cl_fast : FastArm (doorArm 15870) := by unfold FastArm fastBunt fastBody doorArm memBat; kernel_rfl
theorem door_ao_fast : FastArm (doorArm 251387) := by unfold FastArm fastBunt fastBody doorArm memBat; kernel_rfl
theorem door_ts_fast : FastArm (doorArm 502750) := by unfold FastArm fastBunt fastBody doorArm memBat; kernel_rfl

noncomputable section MemCalls

/-- The formula of the gate of `+inlined`. -/
def inlFol : Noun := fastBody armtab.«s6/inlined».arm
/-- The formula of the gate of `+bake-need`. -/
def bakFol : Noun := fastBody armtab.«s6/bake-need».arm
/-- The formula of the gate of `+need-to-ordered`. -/
def ntoFol : Noun := fastBody armtab.«s6/need-to-ordered».arm
/-- The formula of the gate of `+sure-of`. -/
def surFol : Noun := plainBody armtab.«s6/sure-of».arm
/-- The formula of the gate of `+run:comp`. -/
def runFol : Noun := fastBody (doorArm 8191)
/-- The formula of the gate of `+collapse-shape:comp`. -/
def colFol : Noun := fastBody (doorArm 4086)
/-- The formula of the gate of `+coerce-lazy:comp`. -/
def clFol : Noun := fastBody (doorArm 15870)
/-- The formula of the arm `+soft-done:comp`. -/
def sdFol : Noun := doorArm 3580
/-- The formula of the gate of `+add-ops:comp`. -/
def aoFol : Noun := fastBody (doorArm 251387)
/-- The formula of the gate of `+to-straight:comp`. -/
def tsFol : Noun := fastBody (doorArm 502750)

/-- **The payload of the door of `member`**: the core of the gate `comp`, with its sample
`[scc long-ska jets-hot map-local top=~ b]` and the pill's core. -/
def memPay (scN lsN jhN mlN bN : Noun) : Noun := C compGate (C (C scN (C lsN (C jhN (C mlN (C (A 0) bN))))) compileSccContext)

/-- The door of `member` with the state `g`. -/
def memDoorK (g scN lsN jhN mlN bN : Noun) : Noun := C memBat (C g (memPay scN lsN jhN mlN bN))

end MemCalls

/-- **`memDone_run` at the pill's core.**  Each hypothesis is the product of one callee's formula on the sample
that `member` hands it: `hi` `+inlined`, `hr` `+run`, `hk` `+collapse-shape`, `hb` `+bake-need`, `hn3` and `hn4`
`+need-to-ordered`, `hs` `+sure-of`, `hl` `+coerce-lazy`, `hd` `+soft-done`, `ha` `+add-ops`, `ht` `+to-straight`. -/
theorem memDone_compileSccContext (b : Bell) (cape : Cape) (dat : Noun) (hless : b.less = Sock.mk cape dat) (keep : Bool)
    (mN : FinMap Bell (Straight TM)) (hprev : Treap.get mN b = none) (cN : Noun) (c2 : CacheX) (sur : NeedOrd)
    (str : Straight TM) (dn kd F scN lsN jhN crest0 : Noun) (imm : List (Nat × Noun))
    {nmN c1N nexN gen1N nedFN snedN slokN lazR oN g1 g2 g3 g4 g5 g6 g7 gR bnedN sordN nnewN gen3N gen4N gen5N heldN helN freN retsN mineN : Noun}
    (hls : slot? 15 lsN = some heldN)
    (hhg : nock (C by.gut.battery (C (C (C (C cape.toNoun dat) b.fol) (C (A 1) (A 1))) (C by.battery (C heldN layer2))))
      by.gut.battery = some (C helN freN))
    (hrs : slot? 30 c1N = some retsN)
    (hmn : nock (C by.got.battery (C (C (C cape.toNoun dat) b.fol) (C by.battery (C retsN layer2)))) by.got.battery =
      some mineN)
    (hi : nock (C inlFol (C (C (C (C cape.toNoun dat) b.fol) (C lsN (C jhN cN))) compileSccContext)) inlFol = some (C nmN c1N))
    (hr : nock (C runFol (C (C (A 1) (C nmN (C (C (A 1701736292) (A 0)) (A 0))))
      (memDoorK (memGen0 c1N mineN) scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) runFol = some (C nexN gen1N))
    (hk : nock (C colFol (C (C nexN (C (C cape.toNoun helN) freN))
      (memDoorK gen1N scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) colFol =
      some (C (C nedFN (C (C (C snedN slokN) lazR) oN))
        (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR))))))))))
    (hb : nock (C bakFol (C (C nedFN (C cape.toNoun dat)) compileSccContext)) bakFol =
      some (C bnedN (listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm)))
    (hn3 : nock (C ntoFol (C snedN compileSccContext)) ntoFol = some sordN)
    (hn4 : nock (C ntoFol (C bnedN compileSccContext)) ntoFol = some nnewN)
    (hs : nock (C surFol (C (C (C sordN slokN) cape.toNoun) compileSccContext)) surFol = some sur.toNoun)
    (hl : nock (C clFol (C (C nedFN (C oN (C (C (C snedN slokN) lazR) cape.toNoun)))
      (memDoorK (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR))))))))
        scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) clFol = some gen3N)
    (hd : nock (memDoorK gen3N scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)) sdFol = some gen4N)
    (ha : nock (C aoFol (C (C oN (listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm))
      (memDoorK gen4N scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) aoFol = some gen5N)
    (ht : nock (C tsFol (C (C (A 1954047342) (C (C (C bnedN (A 0)) (A 0)) (C (A 0) oN)))
      (memDoorK gen5N scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol)))) tsFol = some (Straight.toNoun str)) :
    finG csiMemBody (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) compileSccContext) (flag keep) (C (mapN mN) cN) b.toNoun =
      some (C (mapN (Treap.put mN b str))
        (Frame.cacheNoun (sureSet c2 b (keptSur true keep (Treap.get c2.rest.sure b) sur)))) :=
  memDone_run compileSccContext_layer2 b cape dat hless keep mN hprev cN c2 sur str dn kd F scN lsN jhN crest0 imm
    (pay := memPay scN lsN jhN (mapN mN) (C (C cape.toNoun dat) b.fol))
    hls hhg hrs hmn compileSccContext_comp (plainArm_nock compArm_plain compileSccContext) (compGate_run _ compileSccContext)
    compileSccContext_inl (fastArm_nock inlArm_fast compileSccContext) hi
    door_run_at (fun _ => fastArm_nock door_run_fast _) hr
    door_col_at (fun _ => fastArm_nock door_col_fast _) hk
    compileSccContext_bak (fastArm_nock bakArm_fast compileSccContext) hb
    compileSccContext_nto (fastArm_nock ntoArm_fast compileSccContext) hn3 hn4
    compileSccContext_sur (plainArm_nock surArm_plain compileSccContext) hs
    door_cl_at (fun _ => fastArm_nock door_cl_fast _) hl
    door_sd_at hd
    door_ao_at (fun _ => fastArm_nock door_ao_fast _) ha
    door_ts_at (fun _ => fastArm_nock door_ts_fast _) ht

end Formalization.Link
