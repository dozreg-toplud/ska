import lemmas.Compiler.PokeLinkFast
import lemmas.Ska.PassMeasureK

/-!
# `+register-template` keeps `core` a jug of sets with path keys (track P, README Gaps 23)

```hoon
++  register-template
  |=  [pax=path tem=sock clue=* reg=regs]
  ^-  regs
  ?>  ?=(^ tem)
  =.  tem  (the normalize trap)
  ?:  (~(has ju core.reg) pax tem)  reg
  =/  batt=sock  (hed:so tem)
  ?>  &(?=(^ batt) (all:ca cape.batt) ?=(^ data.batt))
  =.  new.reg   [[pax tem clue] new.reg]
  =.  core.reg  (~(put ju core.reg) pax tem)
  =.  arms.reg  (index-arms data.batt pax arms.reg)
  ?.  ?=([* ~] pax)
    reg(batt (~(put ju batt.reg) data.batt pax))
  ?>  (all:ca cape.tem)
  reg(root (~(put ju root.reg) data.tem pax))
```

The cut (`tools/gen/rtcut.py`) leaves the parts that do not write `core` opaque: the
normalize trap, `hed:so`, the test, `index-arms`, and in the branch on `pax` (`rtTail_out`)
`all:ca` and the two `put:ju` on `root` and `batt` (run apart: `rtRoot_run`, `rtBatt_run`).
`has:ju` and `put:ju` on `core` are run by `ju_has_gate` and `ju_put_gate` (`rtBat_out`).

* `registerTemplateP_core`: on regs whose `core` is a jug of sets, the regs it answers have
  `core` kept or `put:ju` of `pax` and some sock;
* `RegCore`: `core` of the regs is a jug of sets whose keys are paths (`PathKeys`);
  `registerTemplateP_regCore` and `fastRegO_regCore`: the step and the roll of `%fast` keep it
  where every `pax` is a path (`fastRollO_keeps`, `fastRegO_keeps`: the roll keeps what the
  step keeps).
* `RegsOK` (defined in `PokeLinkJetsP.lean`, the guard of `jetsOfP` and a field of `PGood7`):
  `RegCore` and track F's `RegsGood` (four jugs of sets, the elements of `root` and `batt`
  cells, those of `core` tidy sock cells); `RegsOK.regCore`, `registerTemplateP_regsOK`,
  `fastRegO_regsOK`: kept on every `p` the mold keeps (its paths are not empty since the
  Hoon's 8a6925ef, `pax=(lest knot)`, which answers F's finding `fastempty.hoon`);
  `normTidy` (the normalize trap answers a tidy sock cell, `rtNormBat_tidy` by induction on the
  cape) and `idxSets` (`+index-arms` keeps `arms` a jug of sets: the gate `idxBat_sets`, its trap
  `idxTrap_sets` by induction on `batt`) are proved.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.PokeM FinMap

-- BEGIN gen rtcut
/-- the arm `+register-template`: its gate, 369 cells. -/
def rtArm : Noun := armtab.«s8/register-template».arm
/-- the arm `+index-arms`: its gate, 109 cells. -/
def idxArm : Noun := armtab.«s8/index-arms».arm
/-- the battery of the gate, 355 cells: axis `29` of `rtArm`. -/
def rtBat : Noun := (slot? 29 rtArm).getD (A 0)
/-- the normalize trap on `tem`, 107 cells: axis `469` of `rtBat`. -/
def rtNorm : Noun := (slot? 469 rtBat).getD (A 0)
/-- `(hed:so tem)`, 17 cells: axis `1918` of `rtBat`. -/
def rtHed : Noun := (slot? 1918 rtBat).getD (A 0)
/-- `&(?=(^ batt) (all:ca cape.batt) ?=(^ data.batt))`, 34 cells: axis `7678` of `rtBat`. -/
def rtTest : Noun := (slot? 7678 rtBat).getD (A 0)
/-- `(index-arms data.batt pax arms.reg)`, 16 cells: axis `7863797` of `rtBat`. -/
def rtIdx : Noun := (slot? 7863797 rtBat).getD (A 0)
/-- the branch on `?=([* ~] pax)`, 88 cells: axis `982975` of `rtBat`. -/
def rtTail : Noun := (slot? 982975 rtBat).getD (A 0)
/-- the battery of the normalize trap, 96 cells: axis `61` of `rtNorm`. -/
def rtNormBat : Noun := (slot? 61 rtNorm).getD (A 0)
/-- `(all:ca cape.tem)`, 17 cells: axis `58` of `rtTail`. -/
def rtAllT : Noun := (slot? 58 rtTail).getD (A 0)
/-- `(~(put ju root.reg) data.tem pax)`, 23 cells: axis `949` of `rtTail`. -/
def rtRoot : Noun := (slot? 949 rtTail).getD (A 0)
/-- `(~(put ju batt.reg) data.batt pax)`, 23 cells: axis `125` of `rtTail`. -/
def rtBatt : Noun := (slot? 125 rtTail).getD (A 0)
/-- the battery of the gate, 100 cells: axis `29` of `idxArm`. -/
def idxBat : Noun := (slot? 29 idxArm).getD (A 0)
/-- the battery of the trap, 67 cells: axis `125` of `idxBat`. -/
def idxTrap : Noun := (slot? 125 idxBat).getD (A 0)

theorem rtArm_eq : rtArm = (C (A 8) (C (C (A 1) (C (A 0) (C (C (A 1) (A 0)) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))) (C (C (A 1) rtBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem idxArm_eq : idxArm = (C (A 8) (C (C (A 1) (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (C (C (A 1) idxBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem rtBat_eq : rtBat = (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 7) (C (C (A 10) (C (C (A 26) rtNorm) (C (A 0) (A 1)))) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0x7fff)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 478))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 58)))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 55)) (C (A 8) (C rtHed (C (A 6) (C rtTest (C (C (A 7) (C (C (A 10) (C (C (A 1919) (C (C (C (A 0) (A 28)) (C (C (A 0) (A 58)) (C (A 0) (A 118)))) (C (A 0) (A 1919)))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 478) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 990))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 0) (A 122)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 1918) rtIdx) (C (A 0) (A 1)))) rtTail)))))) (C (A 0) (A 0)))))))))))) (C (A 0) (A 0))))) := by kernel_rfl
theorem rtNorm_eq : rtNorm = (C (A 7) (C (C (C (A 0) (A 26)) (C (A 0) (A 63))) (C (A 8) (C (C (A 1) rtNormBat) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) := by kernel_rfl
theorem rtHed_eq : rtHed = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 175) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rtTest_eq : rtTest = (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 63)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 5))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) := by kernel_rfl
theorem rtIdx_eq : rtIdx = (C (A 8) (C (C (A 9) (C (A 350) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (C (A 0) (A 60)) (C (A 0) (A 3966))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rtTail_eq : rtTail = (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 28))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 57)))) (C (A 1) (A 1))))) (C (C (A 6) (C rtAllT (C (C (A 10) (C (C (A 2) rtRoot) (C (A 0) (A 119)))) (C (A 0) (A 0))))) (C (A 10) (C (C (A 14) rtBatt) (C (A 0) (A 119))))))) := by kernel_rfl
theorem rtNormBat_eq : rtNormBat = (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 6)) (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 24)) (C (A 0) (A 26)))) (C (A 0) (A 1)))))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 59)))) (C (A 0) (A 3)))))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 4)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 0) (A 12)) (C (C (A 0) (A 12)) (C (A 0) (A 4)))))) (C (C (A 0) (A 13)) (C (A 0) (A 5))))))))))))))))))) := by kernel_rfl
theorem rtAllT_eq : rtAllT = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 63)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 244))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rtRoot_eq : rtRoot = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 494))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 245)) (C (A 0) (A 60)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rtBatt_eq : rtBatt = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 1982))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (A 0) (A 60)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem idxBat_eq : idxBat = (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0x7fff)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 58)))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 27)) (C (A 8) (C (C (A 1) idxTrap) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) := by kernel_rfl
theorem idxTrap_eq : idxTrap = (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 123))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 0) (A 122)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 28))) (C (C (A 3) (C (A 0) (A 56))) (C (A 1) (A 1))))) (C (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 9) (C (A 2) (C (A 10) (C (C (A 28) (C (A 0) (A 56))) (C (A 0) (A 1))))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 3) (C (A 0) (A 57))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 28) (C (A 0) (A 57))) (C (A 0) (A 1)))))) (C (A 0) (A 59))))))) (C (A 0) (A 59))))))) := by kernel_rfl
theorem ana_rtArm : slot? armtab.«s8/register-template».cax ana = some rtArm := by kernel_rfl
theorem ana_idxArm : slot? armtab.«s8/index-arms».cax ana = some idxArm := by kernel_rfl
-- END gen rtcut

/-- `+register-template` read back is its battery on `[sam ana]`. -/
theorem registerTemplateP_bat (pax tem clue reg : Noun) :
    registerTemplateP pax tem clue reg = nock (C rtBat (C (C pax (C tem (C clue reg))) ana)) rtBat := by
  unfold registerTemplateP gateSlamCall
  simp [nock_exec, ana_rtArm, rtArm_eq]

/-- `has:ju` answers on a jug of sets. -/
theorem juHasF_sets_some {a b c : Noun} (h : JugSets a) : ∃ t, juHasF mugF b c a = some t := by
  obtain ⟨g, hg, hd⟩ : ∃ g, getF mugF b a = some g ∧ IsSet mugF (unUnit g) := by
    by_cases hx : ∃ s, Get a b s
    · obtain ⟨s, hs⟩ := hx
      exact ⟨_, getF_some h.1 hs, h.2 _ _ hs⟩
    · exact ⟨_, getF_none h.1 (fun v hv => hx ⟨v, hv⟩), IsMap.nil⟩
  obtain ⟨t, ht, -⟩ := hasInF_spec mugF (unUnit g) c hd
  exact ⟨t, by simp only [juHasF, juGetF, hg, Option.map_some, Option.bind_some, ht]⟩

set_option maxHeartbeats 2000000 in
/-- **The branch on `pax`**: `root` edited by `rtRoot` where `pax` is a cell (`?=([* ~] pax)`),
or `batt` by `rtBatt`; `core`, `arms`, `new` kept. -/
theorem rtTail_out {r1 co r3 ar nw out : Noun} (S : Noun) (hS : slot? 119 S = some (C r1 (C co (C r3 (C ar nw)))))
    (h : nock S rtTail = some out) :
    (∃ r1', nock S rtRoot = some r1' ∧ out = C r1' (C co (C r3 (C ar nw))) ∧
      ∃ x, slot? 28 S = some x ∧ wut x = A 0) ∨
    ∃ r3', nock S rtBatt = some r3' ∧ out = C r1 (C co (C r3' (C ar nw))) := by
  rw [rtTail_eq] at h
  simp only [nock_exec, Option.bind_eq_some_iff] at h
  obtain ⟨a, ⟨a1, ⟨x, hx, hw⟩, a2, hp1, ha⟩, a3, hp, h⟩ := h
  rcases pick_eq_some hp with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
  · simp only [nock_exec, Option.bind_eq_some_iff] at h
    obtain ⟨tst, -, nx, hp2, h⟩ := h
    rcases pick_eq_some hp2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp only [nock_exec, hS, Option.bind_eq_some_iff] at h
      obtain ⟨r, hr0, hr⟩ := h
      refine Or.inl ⟨r, hr0, (Option.some.inj hr).symm, x, hx, ?_⟩
      rcases pick_eq_some hp1 with ⟨e, -⟩ | ⟨-, rfl⟩
      · exact (Option.some.inj hw).trans e
      · simp [nock_exec] at ha
    · simp [nock_exec] at h
  · simp only [nock_exec, hS, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr0, hr⟩ := h
    exact Or.inr ⟨r, hr0, (Option.some.inj hr).symm⟩

set_option maxHeartbeats 2000000 in
/-- **The battery of `+register-template`** (any head `B` of the subject), on regs whose `core`
is a jug of sets: the regs kept (`has:ju` said yes), or the normalized sock `t`, `core` put
`pax` to `t`, `new` pushed, `arms` from `rtIdx`, and the branch `rtTail` on that subject. -/
theorem rtBat_out (B pax tem clue r1 co r3 ar nw out : Noun) (hco : JugSets co)
    (h : nock (C B (C (C pax (C tem (C clue (C r1 (C co (C r3 (C ar nw))))))) ana)) rtBat = some out) :
    out = C r1 (C co (C r3 (C ar nw))) ∨
    ∃ t co' bt ix, nock (C B (C (C pax (C tem (C clue (C r1 (C co (C r3 (C ar nw))))))) ana)) rtNorm = some t ∧
      juPutF mugF pax t co = some co' ∧
      nock (C bt (C B (C (C pax (C t (C clue (C r1 (C co' (C r3 (C ar (C (C pax (C t clue)) nw)))))))) ana)))
        rtIdx = some ix ∧
      nock (C bt (C B (C (C pax (C t (C clue (C r1 (C co' (C r3 (C ix (C (C pax (C t clue)) nw)))))))) ana)))
        rtTail = some out := by
  rw [rtBat_eq] at h
  cases tem with
  | atom a => simp [nock_exec] at h
  | cell tc td =>
  cases hN : nock (C B (C (C pax (C (C tc td) (C clue (C r1 (C co (C r3 (C ar nw))))))) ana)) rtNorm with
  | none => simp [nock_exec, hN] at h
  | some t =>
  obtain ⟨b, hb⟩ := juHasF_sets_some (b := pax) (c := t) hco
  have hhas := ju_has_gate layer2 juIn_layer2 pax t co b hb
  cases b with
  | true =>
    simp [nock_exec, hN, ju.arm_at, ju_arm, ju.has.arm_at, ju_has_arm, hhas, loob] at h
    exact Or.inl h.symm
  | false =>
    obtain ⟨co', hco'⟩ := juPutF_sets_some (b := pax) (c := t) hco
    have hput := ju_put_gate layer2 juIn_layer2 pax t co co' hco'
    simp only [nock_exec, hN, ju.arm_at, ju_arm, ju.has.arm_at, ju_has_arm, hhas, Option.bind_eq_some_iff] at h
    obtain ⟨bt, -, tst, -, nx, hp, h⟩ := h
    rcases pick_eq_some hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp only [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput, Option.bind_eq_some_iff] at h
      obtain ⟨_, ⟨ix, hix, hx⟩, h⟩ := h
      cases Option.some.inj hx
      exact Or.inr ⟨t, co', bt, ix, rfl, hco', hix, h⟩
    · simp [nock_exec] at h

/-- **What `+register-template` does to `core`**: on regs whose `core` is a jug of sets, the
regs it answers have `core` kept or `put:ju` of `pax` and some sock. -/
theorem registerTemplateP_core {pax tem clue r1 co r3 ar nw out : Noun} (hco : JugSets co)
    (h : registerTemplateP pax tem clue (C r1 (C co (C r3 (C ar nw)))) = some out) :
    ∃ r1' co' r3' ar' nw', out = C r1' (C co' (C r3' (C ar' nw'))) ∧
      (co' = co ∨ ∃ t, juPutF mugF pax t co = some co') := by
  rw [registerTemplateP_bat] at h
  rcases rtBat_out _ _ _ _ _ _ _ _ _ _ hco h with rfl | ⟨t, co', bt, ix, -, hc, -, ht⟩
  · exact ⟨_, _, _, _, _, rfl, Or.inl rfl⟩
  · rcases rtTail_out (r1 := r1) (co := co') (r3 := r3) (ar := ix) (nw := C (C pax (C t clue)) nw) _
      (by simp [nock_exec]) ht with ⟨_, -, rfl, -⟩ | ⟨_, -, rfl⟩
    · exact ⟨_, _, _, _, _, rfl, Or.inr ⟨t, hc⟩⟩
    · exact ⟨_, _, _, _, _, rfl, Or.inr ⟨t, hc⟩⟩

set_option maxHeartbeats 2000000 in
/-- `rtRoot`: `(~(put ju root.reg) data.tem pax)`. -/
theorem rtRoot_run {bt B pax tc dt clue r1 co r3 ix nw r1' : Noun} (h : juPutF mugF dt pax r1 = some r1') :
    nock (C bt (C B (C (C pax (C (C tc dt) (C clue (C r1 (C co (C r3 (C ix nw))))))) ana))) rtRoot = some r1' := by
  have hput := ju_put_gate layer2 juIn_layer2 dt pax r1 r1' h
  rw [rtRoot_eq]
  simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput]

set_option maxHeartbeats 2000000 in
/-- `rtBatt`: `(~(put ju batt.reg) data.batt pax)`, a crash where `batt` is an atom. -/
theorem rtBatt_run {bt B pax t clue r1 co r3 ix nw out : Noun} (hb : JugSets r3)
    (h : nock (C bt (C B (C (C pax (C t (C clue (C r1 (C co (C r3 (C ix nw))))))) ana))) rtBatt = some out) :
    ∃ bc bd, bt = C bc bd ∧ juPutF mugF bd pax r3 = some out := by
  cases bt with
  | atom a => rw [rtBatt_eq] at h; simp [nock_exec] at h
  | cell bc bd =>
    obtain ⟨r3', e⟩ := juPutF_sets_some (b := bd) (c := pax) hb
    have hput := ju_put_gate layer2 juIn_layer2 bd pax r3 r3' e
    rw [rtBatt_eq] at h
    simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput] at h
    exact ⟨bc, bd, rfl, h ▸ e⟩

/-! ## The invariant of the registrations -/

/-- **The registrations' `core` is a jug of sets whose keys are paths**, on the regs noun
`[root core batt arms new]`.  (The predicate `RG` of `FastKeep` / `FastOK` at the regs noun:
`+register-fast` registers through `+register-template`.) -/
def RegCore (reg : Noun) : Prop :=
  ∃ r1 co r3 ar nw, reg = C r1 (C co (C r3 (C ar nw))) ∧ JugSets co ∧ PathKeys co

theorem regCore_bunt : RegCore regsBunt := ⟨_, _, _, _, _, rfl, jugSets_nil, pathKeys_nil⟩

/-- `put:ju` at a path keeps a jug of sets with path keys. -/
theorem pathKeys_put {co co' pax t : Noun} (h : JugSets co) (hk : PathKeys co) (hp : PathN pax)
    (e : juPutF mugF pax t co = some co') : JugSets co' ∧ PathKeys co' := by
  refine ⟨jugSets_put h e, fun k v hk' => ?_⟩
  obtain ⟨E, -, -, -, hg⟩ := juPutF_spec h.1 h.2 e
  rcases (hg k v).1 hk' with ⟨rfl, -⟩ | ⟨-, hk''⟩
  · exact hp
  · exact hk k v hk''

/-- **`+register-template` at a path keeps `RegCore`.** -/
theorem registerTemplateP_regCore {pax tem clue reg out : Noun} (hp : PathN pax) (hr : RegCore reg)
    (h : registerTemplateP pax tem clue reg = some out) : RegCore out := by
  obtain ⟨r1, co, r3, ar, nw, rfl, hs, hk⟩ := hr
  obtain ⟨r1', co', r3', ar', nw', rfl, e⟩ := registerTemplateP_core hs h
  rcases e with rfl | ⟨t, e⟩
  · exact ⟨_, _, _, _, _, rfl, hs, hk⟩
  · exact ⟨_, _, _, _, _, rfl, pathKeys_put hs hk hp e⟩

/-- **The roll of `%fast` keeps every `P` that `+register-template` keeps** on items with `Q`. -/
theorem fastRollO_keeps (P Q : Noun → Prop)
    (hs : ∀ pax tem reg out, Q (C pax tem) → P reg → registerTemplateP pax tem (A 0) reg = some out → P out) :
    ∀ (l : List Noun) (reg out : Noun), (∀ x ∈ l, Q x) → P reg → fastRollO reg l = some out → P out
  | [], reg, out, _, hr, h => by cases h; exact hr
  | x :: t, reg, out, hl, hr, h => by
    cases x with
    | atom a => simp [fastRollO] at h
    | cell pax tem =>
      simp only [fastRollO] at h
      obtain ⟨reg', h1, h2⟩ := Option.bind_eq_some_iff.1 h
      exact fastRollO_keeps P Q hs t reg' out (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        (hs pax tem reg reg' (hl (C pax tem) List.mem_cons_self) hr h1) h2

/-- The items of a list the mold keeps. -/
theorem listOf_mem {Q : Noun → Prop} : ∀ {n : Noun} {l : List Noun}, ListOf Q n → nounList? n = some l →
    ∀ x ∈ l, Q x
  | Noun.atom a, l, h, e => by
    simp only [ListOf] at h; subst h
    simp only [nounList?, Option.some.injEq] at e; subst e
    simp
  | Noun.cell y t, l, h, e => by
    simp only [nounList?] at e
    obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 e
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact listOf_mem h.2 hl' x hx

/-- **Open (P): the `+cole-match` shape lemma**: on a core that is a jug of sets with path keys,
the pill's `+cole-match` at `hot = ~` answers a crash, `~` or `[~ ring]` (its answer
`[~ [p.n.core axe]]` has a key of `core` and an atom `axe`). -/
def CmShape : Prop :=
  ∀ x sek co ar, JugSets co → PathKeys co → CmRing (coleMatchP x sek co ar (A 0))

/-- The regs `[root core batt arms ~]` of a jets noun. -/
theorem regCore_regOfP {r1 r2 r3 r4 j5 : Noun} (h : RegCore (regOfP (C r1 (C r2 (C r3 (C r4 j5)))))) :
    JugSets r2 ∧ PathKeys r2 := by
  obtain ⟨_, _, _, _, _, e, hs, hk⟩ := h
  simp only [regOfP_shape, Noun.cell.injEq] at e
  obtain ⟨-, rfl, -⟩ := e
  exact ⟨hs, hk⟩

/-- **The regs after the roll of `%fast` keep every `P` that `+register-template` keeps** on
items with `Q`, from `*regs` on `reset`, else from the jets' regs. -/
theorem fastRegO_keeps (P Q : Noun → Prop)
    (hs : ∀ pax tem reg out, Q (C pax tem) → P reg → registerTemplateP pax tem (A 0) reg = some out → P out)
    (hb : P regsBunt) {j p out : Noun} {rs : Bool} (hp : ListOf Q p) (hj : rs = false → P (regOfP j))
    (h : fastRegO j rs p = some out) : P out := by
  unfold fastRegO at h
  split at h
  · obtain ⟨l, hl⟩ := listOf_list hp
    rw [hl, Option.getD_some] at h
    refine fastRollO_keeps P Q hs l _ out (listOf_mem hp hl) ?_ h
    cases rs with
    | true => exact hb
    | false => exact hj rfl
  · cases h

/-- **The regs after the roll of `%fast` keep `RegCore`** on a `p` the mold keeps. -/
theorem fastRegO_regCore {j p out : Noun} {rs : Bool} (hp : FastListN p) (hj : rs = false → RegCore (regOfP j))
    (h : fastRegO j rs p = some out) : RegCore out :=
  fastRegO_keeps RegCore FastItemN (fun _ _ _ _ hq hr e => registerTemplateP_regCore hq.1.listOf hr e) regCore_bunt
    hp hj h

/-! ## The registrations as `+register-fast` needs them (track F's `RegsGood`) -/

/-- `put:ju` of an element with `P` keeps `JugElems P`. -/
theorem jugElems_put {P : Noun → Prop} {a b c out : Noun} (h : JugSets a) (hP : JugElems P a) (hc : P c)
    (e : juPutF mugF b c a = some out) : JugElems P out := by
  obtain ⟨E, -, hEH, -, hg⟩ := juPutF_spec h.1 h.2 e
  intro k s x v hk hx
  have hv := Get_toMap hx
  subst hv
  rcases (hg k s).1 hk with ⟨-, rfl⟩ | ⟨-, hk'⟩
  · rcases (hEH x).1 hx with rfl | ⟨s', hs', hx'⟩
    · exact hc
    · exact hP _ _ _ _ hs' hx'
  · exact hP _ _ _ _ hk' hx

theorem regsOK_bunt : RegsOK regsBunt := regsOK_nil

/-- `RegsOK` has `RegCore`. -/
theorem RegsOK.regCore {r : Noun} : RegsOK r → RegCore r
  | ⟨ro, co, ba, ar, nw, e, _, hco, _, _, hk, _⟩ => ⟨ro, co, ba, ar, nw, e, hco, hk⟩

/-- **The normalize trap of `+register-template` answers a tidy sock cell** (it crashes on a
cape that is not one, and builds `[| ~]`, the sock itself at `&`, or a cell of its two
normalized halves): proved, `normTidy`. -/
def NormTidy : Prop :=
  ∀ B pax tem clue reg t, nock (C B (C (C pax (C tem (C clue reg))) ana)) rtNorm = some t → TidyCell t

/-- The normalize trap's battery on a sample `[c d]` whose cape `c` is a noun: what it answers
is a tidy sock cell (induction on `c`; the two recursive calls are on the halves). -/
theorem rtNormBat_tidy (X : Noun) : ∀ (c d t : Noun),
    nock (C rtNormBat (C (C c d) X)) rtNormBat = some t → TidyCell t
  | Noun.atom a, d, t, h => by
    conv at h => lhs; arg 2; rw [rtNormBat_eq]
    rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with rfl | rfl | ha
    · simp [nock_exec] at h
      subst h
      exact ⟨Cape.yes, d, rfl, trivial⟩
    · simp [nock_exec] at h
      subst h
      exact ⟨Cape.no, A 0, rfl, rfl⟩
    · have h1 : ¬ (1 = a) := by omega
      have h0 : ¬ (0 = a) := by omega
      simp [nock_exec, h0, h1] at h
  | Noun.cell c1 c2, d, t, h => by
    conv at h => lhs; arg 2; rw [rtNormBat_eq]
    cases d with
    | atom b => simp [nock_exec] at h
    | cell d1 d2 =>
      have ih1 := rtNormBat_tidy X c1 d1
      have ih2 := rtNormBat_tidy X c2 d2
      simp [nock_exec] at h
      cases e1 : nock (C rtNormBat (C (C c1 d1) X)) rtNormBat with
      | none => simp [e1] at h
      | some l =>
        obtain ⟨cl, dl, rfl, hl⟩ := ih1 l e1
        cases e2 : nock (C rtNormBat (C (C c2 d2) X)) rtNormBat with
        | none => simp [e1, e2] at h
        | some r =>
          obtain ⟨cr, dr, rfl, hr⟩ := ih2 r e2
          simp only [e1, e2, Option.bind_some] at h
          have tc : ∀ l r x y, ¬ (l = Cape.no ∧ r = Cape.no) → TidyC l x → TidyC r y →
              TidyCell (C (Cape.cell l r).toNoun (C x y)) := fun l r x y h0 hx hy =>
            ⟨Cape.cell l r, C x y, rfl, by simp only [TidyC]; exact ⟨h0, hx, hy⟩⟩
          rcases cl with _ | _ | ⟨a1, a2⟩ <;> rcases cr with _ | _ | ⟨b1, b2⟩ <;>
            simp [nock_exec, Cape.toNoun] at h <;> subst h
          · exact ⟨Cape.yes, _, rfl, trivial⟩
          · exact tc Cape.yes Cape.no _ _ (by simp) hl hr
          · exact tc Cape.yes (Cape.cell b1 b2) _ _ (by simp) hl hr
          · exact tc Cape.no Cape.yes _ _ (by simp) hl hr
          · exact ⟨Cape.no, A 0, rfl, rfl⟩
          · exact tc Cape.no (Cape.cell b1 b2) _ _ (by simp) hl hr
          · exact tc (Cape.cell a1 a2) Cape.yes _ _ (by simp) hl hr
          · exact tc (Cape.cell a1 a2) Cape.no _ _ (by simp) hl hr
          · exact tc (Cape.cell a1 a2) (Cape.cell b1 b2) _ _ (by simp) hl hr

/-- **`NormTidy`**: the normalize trap of `+register-template` answers a tidy sock cell (it
crashes on an atom `tem`). -/
theorem normTidy : NormTidy := by
  intro B pax tem clue reg t h
  rw [rtNorm_eq] at h
  simp only [nock_exec] at h
  rcases tem with a | ⟨c, d⟩
  · conv at h => lhs; arg 2; rw [rtNormBat_eq]
    simp [nock_exec] at h
  · exact rtNormBat_tidy _ c d t h


/-- **`+index-arms` keeps `arms` a jug of sets** (a loop of `has:ju` and `put:ju`): proved,
`idxSets`. -/
def IdxSets : Prop :=
  ∀ bt B pax t clue r1 co r3 ar nw ix, JugSets ar →
    nock (C bt (C B (C (C pax (C t (C clue (C r1 (C co (C r3 (C ar nw))))))) ana))) rtIdx = some ix → JugSets ix

set_option maxHeartbeats 2000000 in
/-- The trap of `+index-arms` keeps `arms` a jug of sets: it puts `batt` to `pax`, then recurs
on the head of `batt` where that is a cell, then on the tail where that is a cell (induction
on `batt`; the recursive calls stay folded). -/
theorem idxTrap_sets (G pax : Noun) (batt : Noun) : ∀ (ar ix : Noun), JugSets ar →
    nock (C idxTrap (C G (C (C batt (C pax ar)) ana))) idxTrap = some ix → JugSets ix := by
  induction batt with
  | atom a =>
    intro ar ix hA h
    obtain ⟨ar1, e⟩ := juPutF_sets_some (b := A a) (c := pax) hA
    have hput := ju_put_gate layer2 juIn_layer2 (A a) pax ar ar1 e
    conv at h => lhs; arg 2; rw [idxTrap_eq]
    simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput] at h
    subst h
    exact jugSets_put hA e
  | cell x z ihx ihz =>
    intro ar ix hA h
    obtain ⟨ar1, e⟩ := juPutF_sets_some (b := C x z) (c := pax) hA
    have hput := ju_put_gate layer2 juIn_layer2 (C x z) pax ar ar1 e
    have h1 := jugSets_put hA e
    conv at h => lhs; arg 2; rw [idxTrap_eq]
    cases x with
    | atom a =>
      simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput] at h
      subst h
      exact h1
    | cell x1 x2 =>
      cases e2 : nock (C idxTrap (C G (C (C (C x1 x2) (C pax ar1)) ana))) idxTrap with
      | none => simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput, e2] at h
      | some ar2 =>
        have h2 := ihx ar1 ar2 h1 e2
        cases z with
        | atom b =>
          simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput, e2] at h
          subst h
          exact h2
        | cell z1 z2 =>
          simp [nock_exec, ju.arm_at, ju_arm, ju.put.arm_at, ju_put_arm, hput, e2] at h
          exact ihz ar2 ix h2 h

set_option maxHeartbeats 2000000 in
/-- The gate of `+index-arms` keeps `arms` a jug of sets: `arms` itself where `has:ju` says
yes, else the trap. -/
theorem idxBat_sets {batt pax ar ix : Noun} (hA : JugSets ar)
    (h : nock (C idxBat (C (C batt (C pax ar)) ana)) idxBat = some ix) : JugSets ix := by
  obtain ⟨b, hb⟩ := juHasF_sets_some (b := batt) (c := pax) hA
  have hhas := ju_has_gate layer2 juIn_layer2 batt pax ar b hb
  rw [idxBat_eq] at h
  cases b with
  | true =>
    simp [nock_exec, ju.arm_at, ju_arm, ju.has.arm_at, ju_has_arm, hhas, loob] at h
    subst h
    exact hA
  | false =>
    simp [nock_exec, ju.arm_at, ju_arm, ju.has.arm_at, ju_has_arm, hhas, loob] at h
    exact idxTrap_sets _ pax batt ar ix hA h

/-- **`IdxSets`**: `+index-arms` keeps `arms` a jug of sets (it crashes where `batt` is an
atom). -/
theorem idxSets : IdxSets := by
  intro bt B pax t clue r1 co r3 ar nw ix hA h
  cases bt with
  | atom a => rw [rtIdx_eq] at h; simp [nock_exec] at h
  | cell bc bd =>
    rw [rtIdx_eq] at h
    simp [nock_exec, ana_idxArm, idxArm_eq] at h
    exact idxBat_sets hA h

theorem regCore_co {r1 co r3 ar nw : Noun} (h : RegCore (C r1 (C co (C r3 (C ar nw))))) : JugSets co := by
  obtain ⟨_, _, _, _, _, e, hs, -⟩ := h
  simp only [Noun.cell.injEq] at e
  obtain ⟨-, rfl, -⟩ := e
  exact hs

/-- **`+register-template` keeps `RegsOK`** at a path that is not empty (its part
`+index-arms` by `idxSets`). -/
theorem registerTemplateP_regsOK {pax tem clue reg out : Noun} (hp : PathN pax)
    (hne : CellN pax) (hr : RegsOK reg) (h : registerTemplateP pax tem clue reg = some out) : RegsOK out := by
  obtain ⟨root, co, batt, ar, nw, rfl, hR, hS, hB, hA, hK, hRc, hBc, hT⟩ := hr
  rw [registerTemplateP_bat] at h
  rcases rtBat_out _ _ _ _ _ _ _ _ _ _ hS h with rfl | ⟨t, co', bt, ix, hn, hc, hi, ht⟩
  · exact ⟨_, _, _, _, _, rfl, hR, hS, hB, hA, hK, hRc, hBc, hT⟩
  · have hT' := jugElems_put hS hT (normTidy _ _ _ _ _ _ hn) hc
    have hA' := idxSets _ _ _ _ _ _ _ _ _ _ _ hA hi
    have hSK := pathKeys_put hS hK hp hc
    obtain ⟨c, d, rfl, -⟩ := normTidy _ _ _ _ _ _ hn
    rcases rtTail_out (r1 := root) (co := co') (r3 := batt) (ar := ix) (nw := C (C pax (C (C c.toNoun d) clue)) nw) _
      (by simp [nock_exec]) ht with ⟨r1', hr1, rfl, x, hx, hw⟩ | ⟨r3', hr3, rfl⟩
    · obtain ⟨root', e⟩ := juPutF_sets_some (b := d) (c := pax) hR
      rw [rtRoot_run e] at hr1
      cases hr1
      have hpx : CellN pax := by
        simp [nock_exec] at hx
        subst hx
        cases pax with
        | atom a => simp [nock_exec] at hw
        | cell y z => exact ⟨y, z, rfl⟩
      exact ⟨_, _, _, _, _, rfl, jugSets_put hR e, hSK.1, hB, hA', hSK.2,
        jugElems_put hR hRc (lestOf_of_cell hp hpx) e, hBc, hT'⟩
    · obtain ⟨bc, bd, rfl, e⟩ := rtBatt_run hB hr3
      exact ⟨_, _, _, _, _, rfl, hR, hSK.1, jugSets_put hB e, hA', hSK.2, hRc,
        jugElems_put hB hBc (lestOf_of_cell hp hne) e, hT'⟩

/-- **The regs after the roll of `%fast` keep `RegsOK`** on every `p` the mold keeps (its paths
are not empty). -/
theorem fastRegO_regsOK {j p out : Noun} {rs : Bool} (hp : FastListN p)
    (hj : rs = false → RegsOK (regOfP j)) (h : fastRegO j rs p = some out) : RegsOK out :=
  fastRegO_keeps RegsOK FastItemN (fun _ _ _ _ hq hr e => registerTemplateP_regsOK hq.1.listOf hq.1.cell hr e)
    regsOK_bunt hp hj h

end Compiler
end Formalization
