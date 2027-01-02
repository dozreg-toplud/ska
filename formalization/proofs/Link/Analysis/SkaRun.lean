import proofs.Link.Analysis.SkaCull
import proofs.Link.Analysis.MsgCa
import proofs.Link.Analysis.FoldDark

/-!
# `+run` of the core of `+ska-callgraph`

The arm `95` of the core `K` (`SkaCore.lean`) against `Ana.runStep`, over an
evaluator `nockW c` with `c` equal to `nock` off `FFar`, with the trap
`fol-loop` as a parameter (`GoIsW`).

The battery `ska_run.battery` counts the run, reads the old datum with
`+git-g`, pushes `bus`, `fol` and `sub`, and runs `[8 runFolF runDatumF]`:
`runFolF` builds `gen` and the trap's subject and kicks the trap
(`ska_run_battery_eq`, by the kernel), and `runDatumF` makes the datum from
the trap's result and writes it into `g`.  The datum construction is its own
lemma (`run_datum`), so a change to it (for example `less-code` merged with
the old entry's) changes only that lemma.

The test of `moved` and the two `=?` on `indi` and `seek` compare products
through `+fold-dark` (`FoldDark.lean`), the two `=?` by the gate `pf` that
`+run` pushes (`rdPf`, `rd_pf_run`).  `+fold-dark` can crash, so `run_datum`
gives the noun of `Ana.runEnd` where that returns and a crash where it is
`none` (`run_datum_crash`).
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {R : Type}

set_option linter.unusedSimpArgs false

/-! ## The formulas -/

/-- `less-code` (1813f09): `old`, the cape of the old datum's `less-code`
(axis `502`, `|` for an atom), then `+app:ca` of `+uni:ca` of `want` (axis
`58` below the two pushes) and `old` (`6`), and `bus` (`126`). -/
def rdLess : Noun :=
  (C (A 8) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 1014))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 1)) (C (A 0) (A 2028))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 65535)))) (C (A 9) (C (A 341) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 65535)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))) (C (A 0) (A 254)))) (C (A 0) (A 2))))))))))

def rdDark : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 126))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 1)) (C (A 0) (A 252)))))

def rdIndi : Noun :=
  (C (A 10) (C (C (A 118) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 131071)))) (C (A 9) (C (A 171) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 246)) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1))))

def rdNew : Noun :=
  (C (C (A 0) (A 478)) (C (C (A 0) (A 56)) (C (C (A 0) (A 6)) (C (C (A 0) (A 118)) (C (C (A 0) (A 238)) (C (C (A 0) (A 114)) (C (A 0) (A 958))))))))

def rdPm : Noun :=
  (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0xfffffff)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 0x3efffe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 16380))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 9) (C (A msg_anno.axis) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 0) (A 2)) (C (C (A 0) (A 252)) (C (A 0) (A 253))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 0) (A 1022)) (C (C (A 0) (A 252)) (C (A 0) (A 253))))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 0x3ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 0) (A 2)) (C (C (A 0) (A 252)) (C (A 0) (A 253))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 0) (A 1022)) (C (C (A 0) (A 252)) (C (A 0) (A 253))))))))) (C (A 0) (A 2)))))))))))

def rdProd : Noun :=
  (C (A 10) (C (C (A 892) (C (A 0) (A 4))) (C (A 0) (A 1))))

def rdMap : Noun :=
  (C (A 10) (C (C (A 893) (C (A 0) (A 5))) (C (A 0) (A 1))))

def rdMoved : Noun :=
  (C (A 10) (C (C (A 0x3efffe) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x64696f76)) (C (A 0) (A 0x3ff7c)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (C (A 8) (C (C (A 9) (C (A fold_dark.axis) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (A 0) (A 5))) (C (C (A 8) (C (C (A 9) (C (A fold_dark.axis) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7ff7c))) (C (A 0) (A 2)))))))) (C (A 0) (A 0x3ff7d))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x1fffffff)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7efffe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7ffc))) (C (A 0) (A 2)))))))) (C (A 0) (A 0x3efffe)))))) (C (A 0) (A 1))))

/-- The battery of the gate `pf` of `+run`: `[less-code.d (fold-dark prod.d) map.d]`. -/
def rdPfBat : Noun :=
  (C (C (A 0) (A 54)) (C (C (A 8) (C (C (A 9) (C (A fold_dark.axis) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 1916))) (C (A 0) (A 2)))))))) (C (A 0) (A 893))))

/-- The sample of the gate `pf` as it is pushed: the bunt of `datum`. -/
def rdPfBunt : Noun :=
  (C (A 0) (C (C (A 0) (A 0)) (C (C (A 1) (A 0)) (C (A 1) (C (A 1) (C (C (A 0x64696f76) (A 0)) (A 0)))))))

/-- The push of the gate `pf`. -/
def rdPf : Noun :=
  C (A 8) (C (C (A 1) rdPfBunt) (C (C (A 1) rdPfBat) (C (A 0) (A 1))))

def rdIndi2 : Noun :=
  (C (A 10) (C (C (A 238) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 8190))) (C (A 0) (A 2)))))))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 238)) (C (A 0) (A 0xffee)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 0xfffff)))) (C (A 9) (C (A 171) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A armtab.«s8/msg-ca».cax) (C (A 0) (A 0x3ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 494)) (C (A 0) (A 0x1ffee)))) (C (A 0) (A 2)))))))))) (C (A 0) (A 62)))) (C (A 0) (A 2)))))))) (C (A 0) (A 238)))))) (C (A 0) (A 1))))

def rdSeek : Noun :=
  (C (A 10) (C (C (A 478) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) (C (A 0) (A 238))) (C (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 8190))) (C (A 0) (A 2)))))))) (C (A 0) (A 0xffee))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 478)) (C (A 0) (A 0x1ffde)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 9) (C (A armtab.«s8/msg-ca».cax) (C (A 0) (A 0x3ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 990)) (C (A 0) (A 0x3ffde)))) (C (A 0) (A 2)))))))) (C (A 0) (A 478)))))) (C (A 0) (A 1))))

def rdChanged : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 7) (C (C (A 0) (A 14)) (C (C (A 0) (A 14)) (C (C (A 0) (A 252)) (C (C (A 0) (A 253)) (C (C (A 0) (A 30)) (C (A 0) (A 62)))))))) (C (A 7) (C (C (A 0) (A 4094)) (C (C (A 0) (A 14)) (C (C (A 0) (A 252)) (C (C (A 0) (A 253)) (C (C (A 0) (A 30)) (C (A 0) (A 62)))))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0)))))

def rdTick : Noun :=
  (C (A 10) (C (C (A 0x1fdfffe) (C (A 4) (C (A 0) (A 0x1fdfffe)))) (C (A 0) (A 1))))

def rdTicks : Noun :=
  (C (A 10) (C (C (A 0x3fbfffe) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7fbfffe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 0x1fffc)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 0x1fdfffe)) (C (A 6) (C (C (A 0) (A 2)) (C (C (A 0) (A 0x1fdfffe)) (C (A 7) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffffff)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7fbfffe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 0x1fffc)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 0) (A 0))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 3)))))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1))))

/-- `caps` of the state at the end of `+run`. -/
def rdCaps : Noun :=
  (C (A 8) (C (C (A 0) (A 246)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 0x3fdfffffe)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7fdfffffe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 0x7fff9)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7fdfffffe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 0x7fff9)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 12)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))))))))

def rdFin : Noun :=
  (C (C (C (A 0) (A 32638)) (C (C (A 0) (A 65278)) (C (A 0) (A 2)))) (C (A 10) (C (C (A 0x3fffe) rdCaps) (C (A 10) (C (C (A 2) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 0x3fdfe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 0x1fffc)) (C (A 0) (A 62)))) (C (A 0) (A 2))))))))) (C (A 0) (A 65279)))))))

/-- The datum construction of `+run`, the formula after `fol-loop`. -/
def runDatumF : Noun :=
  C (A 8) (C rdLess (C (A 8) (C rdDark (C (A 7) (C rdIndi (C (A 8) (C rdNew (C (A 8) (C rdPm (C (A 7) (C rdProd (C (A 7) (C rdMap (C (A 7) (C rdMoved (C (A 8) (C rdPf (C (A 7) (C rdIndi2 (C (A 7) (C rdSeek (C (A 8) (C rdChanged (C (A 7) (C rdTick (C (A 7)
    (C rdTicks rdFin)))))))))))))))))))))))))))

/-- The run of `fol-loop` in `+run`: its `gen` and the trap, kicked. -/
def runFolF : Noun :=
  (C (A 8) (C (C (C (A 1) (A 1)) (C (C (A 1) (A 1)) (C (C (A 1) (A 1)) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 0) (A 1018)) (C (C (A 1) (A 1)) (C (A 0) (A 1019))))))))) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (A 1)) (C (A 7) (C (C (A 8) (C (C (A 1) fol_loop.battery) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x706f6f6c2d6c6f66) (C (C (A 0) (A 0x7ffffff)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))))))

/-- `=/  kon  (~(gut by kons.st) id |)`. -/
def rdKon : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1fffff)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 0x3effffe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))))) (C (A 0) (A 2))))))))

/-- The battery of `+run`, split at the trap and the datum construction. -/
theorem ska_run_battery_eq : ska_run.battery =
    (C (A 7) (C (C (A 10) (C (C (A 14680062) (C (A 4) (C (A 0) (A 14680062)))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 118)) (C (A 0) (A 28)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 56)) (C (A 8) (C rdKon (C (A 8) (C (C (A 0) (A 249)) (C (A 8) (C (C (C (A 0) (A 14)) (C (A 1) (A 1))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C runFolF runDatumF)))))))))))))))) := by kernel_rfl

/-! ## The context -/

theorem K_lib {K : Noun} (h : slot? 31 K = some ana) : slot? 127 K = some lib := by
  have h' : slot? 31 K = slot? 1 ana := by rw [h]; rfl
  have := slot_spine (by omega) (by omega) h' 2
  simp only [show 2 ^ 2 * (31 + 1) - 1 = 127 from rfl, show 2 ^ 2 * (1 + 1) - 1 = 7 from rfl] at this
  rw [this, show (7 : Nat) = patch_prod.lib.axis from rfl, patch_prod.lib.arm_at]

/-- The gate `pf` as `+run` pushes it in the context `X`. -/
def rdPfGate (X : Noun) : Noun := C rdPfBat (C rdPfBunt X)

/-- **The gate `pf`** on a datum, in a context `X` that holds the analysis
core at axis `0xffff`: `[less-code.d (fold-dark prod.d) map.d]`, a crash where
`+fold-dark` crashes. -/
theorem rd_pf_run (X : Noun) (hX : slot? 0x1ffff X = some ana) (cal nomm less indi seek : Noun) (prod : Sock)
    (map area : Noun) :
    nock (C rdPfBat (C (C cal (C nomm (C less (C indi (C seek (C (C prod.toNoun map) area)))))) X)) rdPfBat
      = (foldDark prod).map fun f => C less (C f.toNoun map) := by
  nock_open rdPfBat
  cases e : foldDark prod <;>
    simp [nock_exec, hX, fold_dark.arm_at, fold_dark_arm, fold_dark_pill, e]

/-! ## The datum construction, piece by piece -/

section datum
variable (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
  (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (kon sb x : Noun) (id : Ident)
  (data : FDatum FinMap) (out : FolOut)

/-- The subject of `runDatumF` below its pushes: the result of `fol-loop`,
`sub`, `fol`, `bus`, the old datum and the gate of `+run`. -/
noncomputable def dBase (gen : GenS FinMap R) : Noun :=
  C (folOutNoun regsNoun (out, gen)) (C (Anno.toNoun ⟨id.1, A 1⟩) (C id.2 (C kon (C id.1.toNoun
    (C data.toNoun (C sb (C (C (identNoun id) x) K)))))))

include hcf hK in
/-- `less-code`, `dark`, `indi` and the new datum. -/
theorem run_datum_new (gen : GenS FinMap R) (F : Noun) :
    nockW c (dBase regsNoun K kon sb x id data out gen)
      (C (A 8) (C rdLess (C (A 8) (C rdDark (C (A 7) (C rdIndi (C (A 8) (C rdNew F))))))))
    = nockW c (C (FDatum.toNoun ⟨gen.callees, out.nomm, Ca.app (Ca.uni gen.want (darkOf data.less)) id.1,
          Ca.lack gen.indi (darkOf id.1), gen.seek, out.prod.sock, out.prod.src, gen.area⟩)
        (C (darkOf id.1).toNoun (C (Ca.app (Ca.uni gen.want (darkOf data.less)) id.1).toNoun
          (dBase regsNoun K kon sb x id data out { gen with indi := Ca.lack gen.indi (darkOf id.1) })))) F := by
  have hlib := K_lib hK
  have hsv : Sock.void.toNoun = A 0x64696f76 := rfl
  have hsm : ∀ c n, (Sock.mk c n).toNoun = C c.toNoun n := fun _ _ => rfl
  obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
  obtain ⟨bus, fol⟩ := id
  obtain ⟨dcal, dnomm, dless, dindi, dseek, dprod, dmap, darea⟩ := data
  -- `old`: the cape of the old `less-code`, `|` for the atom `%void`
  have hua := ca_uni_pill want (darkOf dless)
  cases dless with
  | void =>
    simp only [darkOf] at hua
    cases bus with
    | void =>
      have hca := ca_app_pill (Ca.uni want Cape.no) Sock.void
      have hla := ca_lack_pill indi (darkOf Sock.void)
      simp only [hsv, darkOf, Cape.toNoun] at hca hla hua
      simp (disch := ffar_disch) [hca, hla, hua, dBase, rdLess, rdDark, rdIndi, rdNew, nock_exec, hcf, hlib,
        folOutNoun, FolOut.toNoun, GenS.toNoun, Anno.toNoun, FDatum.toNoun, darkOf, hsv, hsm, Cape.toNoun,
        ca.lib.arm_at, ca_lib_arm, ca.app.arm_at, ca_app_arm, ca_app_pill, ca.lack.arm_at, ca_lack_arm, ca_lack_pill,
        ca.uni.arm_at, ca_uni_arm]
    | mk cp dt =>
      have hca := ca_app_pill (Ca.uni want Cape.no) (Sock.mk cp dt)
      have hla := ca_lack_pill indi (darkOf (Sock.mk cp dt))
      simp only [hsm, darkOf, Cape.toNoun] at hca hla hua
      simp (disch := ffar_disch) [hca, hla, hua, dBase, rdLess, rdDark, rdIndi, rdNew, nock_exec, hcf, hlib,
        folOutNoun, FolOut.toNoun, GenS.toNoun, Anno.toNoun, FDatum.toNoun, darkOf, hsv, hsm, Cape.toNoun,
        ca.lib.arm_at, ca_lib_arm, ca.app.arm_at, ca_app_arm, ca_app_pill, ca.lack.arm_at, ca_lack_arm, ca_lack_pill,
        ca.uni.arm_at, ca_uni_arm]
  | mk lc ld =>
    simp only [darkOf] at hua
    cases bus with
    | void =>
      have hca := ca_app_pill (Ca.uni want lc) Sock.void
      have hla := ca_lack_pill indi (darkOf Sock.void)
      simp only [hsv, darkOf, Cape.toNoun] at hca hla
      simp (disch := ffar_disch) [hca, hla, hua, dBase, rdLess, rdDark, rdIndi, rdNew, nock_exec, hcf, hlib,
        folOutNoun, FolOut.toNoun, GenS.toNoun, Anno.toNoun, FDatum.toNoun, darkOf, hsv, hsm, Cape.toNoun,
        ca.lib.arm_at, ca_lib_arm, ca.app.arm_at, ca_app_arm, ca_app_pill, ca.lack.arm_at, ca_lack_arm, ca_lack_pill,
        ca.uni.arm_at, ca_uni_arm]
    | mk cp dt =>
      have hca := ca_app_pill (Ca.uni want lc) (Sock.mk cp dt)
      have hla := ca_lack_pill indi (darkOf (Sock.mk cp dt))
      simp only [hsm, darkOf] at hca hla
      simp (disch := ffar_disch) [hca, hla, hua, dBase, rdLess, rdDark, rdIndi, rdNew, nock_exec, hcf, hlib,
        folOutNoun, FolOut.toNoun, GenS.toNoun, Anno.toNoun, FDatum.toNoun, darkOf, hsv, hsm, Cape.toNoun,
        ca.lib.arm_at, ca_lib_arm, ca.app.arm_at, ca_app_arm, ca_app_pill, ca.lack.arm_at, ca_lack_arm, ca_lack_pill,
        ca.uni.arm_at, ca_uni_arm]

include hcf hK in
/-- `pm`: the merge of the products, `+msg-anno` when `id` is in `moved`,
else `+double-int`. -/
theorem run_datum_pm (gen : GenS FinMap R) (dn : FDatum FinMap) (dark less F : Noun) :
    nockW c (C dn.toNoun (C dark (C less (dBase regsNoun K kon sb x id data out gen)))) (C (A 8) (C rdPm F))
    = nockW c (C (mergeProd (Treap.has gen.st.moved id) ⟨dn.prod, dn.map⟩ ⟨data.prod, data.map⟩).toNoun
        (C dn.toNoun (C dark (C less (dBase regsNoun K kon sb x id data out gen))))) F := by
  have hl2 := K_layer2 hK
  have hlib := K_lib hK
  obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  have hhas : nock (C in.has.battery (C (identNoun id) (C in.battery (C (Treap.setNoun moved) layer2))))
      in.has.battery = some (loob (Treap.has moved id)) := has_in_setNoun moved id
  have hma := msg_anno_pill ⟨dn.prod, dn.map⟩ ⟨data.prod, data.map⟩
  have hdi := double_int_pill ⟨dn.prod, dn.map⟩ ⟨data.prod, data.map⟩
  simp only [Anno.toNoun] at hma hdi
  cases hm : Treap.has moved id
  · simp (disch := ffar_disch) [hm, hhas, hma, hdi, dBase, rdPm, nock_exec, hcf, hl2, hK, hlib, folOutNoun,
      FolOut.toNoun, GenS.toNoun, SkaState.toNoun, Anno.toNoun, FDatum.toNoun, mergeProd, in.arm_at, in_arm,
      in.has.arm_at, has_in_arm, msg_anno.arm_at, msg_anno_arm, double_int.arm_at, double_int_arm, loob]
  · simp (disch := ffar_disch) [hm, hhas, hma, hdi, dBase, rdPm, nock_exec, hcf, hl2, hK, hlib, folOutNoun,
      FolOut.toNoun, GenS.toNoun, SkaState.toNoun, Anno.toNoun, FDatum.toNoun, mergeProd, in.arm_at, in_arm,
      in.has.arm_at, has_in_arm, msg_anno.arm_at, msg_anno_arm, double_int.arm_at, double_int_arm, loob]

theorem void_noun_ne {s : Sock} (h : s ≠ Sock.void) : ¬ A 0x64696f76 = s.toNoun := by
  cases s with
  | void => exact absurd rfl h
  | mk c n => intro e; cases e

include hK in
/-- The analysis core in the subject of the datum construction after its
four pushes: where the calls of `+fold-dark` find it. -/
theorem dBase_ana (gen : GenS FinMap R) (n1 n2 n3 n4 : Noun) :
    slot? 0x1ffff (C n1 (C n2 (C n3 (C n4 (dBase regsNoun K kon sb x id data out gen))))) = some ana := by
  unfold dBase
  simp [nock_exec, hK]

/-- Whether `+run` puts `id` into `moved`:
`&(!?=(%void prod.data) !=([(fold-dark sock.pm) src.pm] [(fold-dark prod.data) map.data]))`,
with `pmF` and `oldF` the two socks that `+fold-dark` returns. -/
def movedCond (old : Datum) (pm : Anno) (pmF oldF : Sock) : Prop :=
  old.prod ≠ Sock.void ∧ (pmF, pm.src) ≠ (oldF, old.map)

instance (old : Datum) (pm : Anno) (pmF oldF : Sock) : Decidable (movedCond old pm pmF oldF) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `moved` after the run. -/
noncomputable def movedSet (old : Datum) (pm : Anno) (pmF oldF : Sock) (id : Ident) (m : FinMap Ident Unit) :
    FinMap Ident Unit :=
  if movedCond old pm pmF oldF then Treap.ins m id else m

include hcf hK in
/-- The product and its map into the new datum, and `moved`, where the two
calls of `+fold-dark` return. -/
theorem run_datum_moved (gen : GenS FinMap R) (dn : FDatum FinMap) (pm : Anno) (pmF oldF : Sock)
    (hp : foldDark pm.sock = some pmF) (ho : foldDark data.prod = some oldF) (dark less F : Noun) :
    nockW c (C pm.toNoun (C dn.toNoun (C dark (C less (dBase regsNoun K kon sb x id data out gen)))))
      (C (A 7) (C rdProd (C (A 7) (C rdMap (C (A 7) (C rdMoved F))))))
    = nockW c (C pm.toNoun (C (FDatum.toNoun { dn with prod := pm.sock, map := pm.src }) (C dark (C less
        (dBase regsNoun K kon sb x id data out
          { gen with st := { gen.st with moved := movedSet data.core pm pmF oldF id gen.st.moved } }))))) F := by
  have hl2 := K_layer2 hK
  obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  have hput : nock (C in.put.battery (C (identNoun id) (C in.battery (C (Treap.setNoun moved) layer2))))
      in.put.battery = some (Treap.setNoun (Treap.ins moved id)) := put_in_setNoun moved id
  have hsv : Sock.void.toNoun = A 0x64696f76 := rfl
  by_cases hv : data.prod = Sock.void
  · have hc : ¬ movedCond data.core pm pmF oldF := fun h => h.1 hv
    simp only [movedSet, ite_eq_right hc]
    simp (disch := ffar_disch) [hv, hsv, dBase, rdProd, rdMap, rdMoved, nock_exec, hcf, hl2, folOutNoun,
      FolOut.toNoun, GenS.toNoun, SkaState.toNoun, Anno.toNoun, FDatum.toNoun]
  · have hv' := void_noun_ne hv
    by_cases hq : pmF = oldF ∧ pm.src = data.map
    · have hc : ¬ movedCond data.core pm pmF oldF := fun h => h.2 (by rw [hq.1, hq.2]; rfl)
      simp only [movedSet, ite_eq_right hc]
      obtain ⟨e1, e2⟩ := hq
      subst e1
      simp (disch := ffar_disch) [hv', e2, hp, ho, dBase, rdProd, rdMap, rdMoved, nock_exec, hcf, hl2, hK,
        folOutNoun, FolOut.toNoun, GenS.toNoun, SkaState.toNoun, Anno.toNoun, FDatum.toNoun, fold_dark.arm_at,
        fold_dark_arm, fold_dark_pill]
    · have hc : movedCond data.core pm pmF oldF :=
        ⟨hv, fun e => hq ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
      have hq' : ¬ (pmF.toNoun = oldF.toNoun ∧ pm.src = data.map) := fun h =>
        hq ⟨SkaModel.Ana.Sock.toNoun_inj _ _ h.1, h.2⟩
      simp only [movedSet, ite_eq_left hc]
      simp (disch := ffar_disch) [hv', hq', hp, ho, hput, dBase, rdProd, rdMap, rdMoved, nock_exec, hcf, hl2, hK,
        folOutNoun, FolOut.toNoun, GenS.toNoun, SkaState.toNoun, Anno.toNoun, FDatum.toNoun, in.arm_at, in_arm,
        in.put.arm_at, put_in_arm, fold_dark.arm_at, fold_dark_arm, fold_dark_pill]

include hK in
/-- The same step where the old product is `%void`: `+fold-dark` is not
called, and `moved` stays. -/
theorem run_datum_moved_void (gen : GenS FinMap R) (dn : FDatum FinMap) (pm : Anno)
    (hv : data.prod = Sock.void) (dark less F : Noun) :
    nockW c (C pm.toNoun (C dn.toNoun (C dark (C less (dBase regsNoun K kon sb x id data out gen)))))
      (C (A 7) (C rdProd (C (A 7) (C rdMap (C (A 7) (C rdMoved F))))))
    = nockW c (C pm.toNoun (C (FDatum.toNoun { dn with prod := pm.sock, map := pm.src }) (C dark (C less
        (dBase regsNoun K kon sb x id data out gen))))) F := by
  have hl2 := K_layer2 hK
  obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  have hsv : Sock.void.toNoun = A 0x64696f76 := rfl
  simp [hv, hsv, dBase, rdProd, rdMap, rdMoved, nock_exec, hl2, folOutNoun,
    FolOut.toNoun, GenS.toNoun, SkaState.toNoun, Anno.toNoun, FDatum.toNoun]

include hcf hK in
/-- The same step where the old product is not `%void` and one of the two
calls of `+fold-dark` crashes: the step crashes. -/
theorem run_datum_moved_crash (gen : GenS FinMap R) (dn : FDatum FinMap) (pm : Anno)
    (hv : data.prod ≠ Sock.void) (h : foldDark pm.sock = none ∨ foldDark data.prod = none)
    (dark less F : Noun) :
    nockW c (C pm.toNoun (C dn.toNoun (C dark (C less (dBase regsNoun K kon sb x id data out gen)))))
      (C (A 7) (C rdProd (C (A 7) (C rdMap (C (A 7) (C rdMoved F)))))) = none := by
  have hv' := void_noun_ne hv
  rcases h with hp | ho
  · simp (disch := ffar_disch) [hv', hp, dBase, rdProd, rdMap, rdMoved, nock_exec, hcf, hK, Anno.toNoun,
      FDatum.toNoun, fold_dark.arm_at, fold_dark_arm, fold_dark_pill]
  · cases hp : foldDark pm.sock <;>
      simp (disch := ffar_disch) [hv', hp, ho, dBase, rdProd, rdMap, rdMoved, nock_exec, hcf, hK, Anno.toNoun,
        FDatum.toNoun, fold_dark.arm_at, fold_dark_arm, fold_dark_pill]

theorem sock_toNoun_iff (a b : Sock) : a.toNoun = b.toNoun ↔ a = b :=
  ⟨SkaModel.Ana.Sock.toNoun_inj a b, fun h => h ▸ rfl⟩

theorem cape_toNoun_iff (a b : Cape) : a.toNoun = b.toNoun ↔ a = b :=
  ⟨SkaModel.Ana.Cape.toNoun_inj a b, fun h => h ▸ rfl⟩

/-- The push of the gate `pf`. -/
theorem run_datum_pf (X F : Noun) :
    nockW c X (C (A 8) (C rdPf F)) = nockW c (C (rdPfGate X) X) F := by
  simp [rdPf, rdPfGate, nock_exec]

/-- `indi` of the new datum after the `=?` of `+run`; `pmF` and `oldF` are
the products of the new and of the old datum through `+fold-dark`. -/
def indiSet (dn : FDatum FinMap) (old : Datum) (dark : Cape) (pmF oldF : Sock) : Cape :=
  if (dn.less, pmF, dn.map) = (old.less, oldF, old.map) ∧ dn.indi ≠ old.indi then
    Ca.lack (msgCa dn.indi old.indi) dark
  else dn.indi

/-- `seek` of the new datum after the `=?` of `+run`. -/
def seekSet (dn : FDatum FinMap) (old : Datum) (pmF oldF : Sock) : Cape :=
  if (dn.less, pmF, dn.map, dn.indi) = (old.less, oldF, old.map, old.indi) ∧ dn.seek ≠ old.seek then
    msgCa dn.seek old.seek
  else dn.seek

include hcf in
/-- The `=?` on `indi` crashes where `+fold-dark` crashes on the product of
the new datum: `(pf data-new)` is its first computation. -/
theorem run_datum_indi_crash (X : Noun) (hX : slot? 0x1ffff X = some ana) (pm : Noun) (dn : FDatum FinMap)
    (hp : foldDark dn.prod = none) (rest F : Noun) :
    nockW c (C (rdPfGate X) (C pm (C dn.toNoun rest))) (C (A 7) (C rdIndi2 F)) = none := by
  have hpf := rd_pf_run X hX
  simp (disch := ffar_disch) [hpf, hp, rdIndi2, rdPfGate, nock_exec, hcf, FDatum.toNoun]

include hcf hK in
/-- The `=?` on `indi`, through the gate `pf`, `+msg-ca` and `+lack:ca`. -/
theorem run_datum_indi (X : Noun) (hX : slot? 0x1ffff X = some ana) (gen : GenS FinMap R) (dn : FDatum FinMap)
    (pmF oldF : Sock) (hp : foldDark dn.prod = some pmF) (ho : foldDark data.prod = some oldF)
    (pm : Noun) (dark : Cape) (less F : Noun) :
    nockW c (C (rdPfGate X) (C pm (C dn.toNoun (C dark.toNoun (C less (dBase regsNoun K kon sb x id data out gen))))))
      (C (A 7) (C rdIndi2 F))
    = nockW c (C (rdPfGate X) (C pm (C (FDatum.toNoun { dn with indi := indiSet dn data.core dark pmF oldF })
        (C dark.toNoun (C less (dBase regsNoun K kon sb x id data out gen)))))) F := by
  have hlib := K_lib hK
  have hla := ca_lack_pill (msgCa dn.indi data.indi) dark
  have hmc := msg_ca_gate ana dn.indi data.indi
  have hpf := rd_pf_run X hX
  by_cases h1 : dn.less = data.less ∧ pmF = oldF ∧ dn.map = data.map
  · by_cases h2 : dn.indi = data.indi
    · simp (disch := ffar_disch) [indiSet, FDatum.core, h1, h2, hpf, hp, ho, dBase, rdIndi2, rdPfGate, nock_exec,
        hcf, hlib, hK, sock_toNoun_iff, cape_toNoun_iff, FDatum.toNoun]
    · simp (disch := ffar_disch) [indiSet, FDatum.core, h1, h2, hpf, hp, ho, hla, hmc, dBase, rdIndi2, rdPfGate,
        nock_exec, hcf, hlib, hK, sock_toNoun_iff, cape_toNoun_iff, FDatum.toNoun, ca.lib.arm_at, ca_lib_arm,
        ca.lack.arm_at, ca_lack_arm, msg_ca_arm_at, msg_ca_arm]
  · have h1' : ¬ (dn.less = data.less ∧ pmF = oldF ∧ dn.map = data.map) := h1
    simp (disch := ffar_disch) [indiSet, FDatum.core, h1', hpf, hp, ho, dBase, rdIndi2, rdPfGate, nock_exec, hcf,
      hlib, hK, sock_toNoun_iff, cape_toNoun_iff, FDatum.toNoun]

include hcf hK in
/-- The `=?` on `seek`, through the gate `pf` and `+msg-ca`. -/
theorem run_datum_seek (X : Noun) (hX : slot? 0x1ffff X = some ana) (gen : GenS FinMap R) (dn : FDatum FinMap)
    (pmF oldF : Sock) (hp : foldDark dn.prod = some pmF) (ho : foldDark data.prod = some oldF)
    (pm dark less F : Noun) :
    nockW c (C (rdPfGate X) (C pm (C dn.toNoun (C dark (C less (dBase regsNoun K kon sb x id data out gen))))))
      (C (A 7) (C rdSeek F))
    = nockW c (C (rdPfGate X) (C pm (C (FDatum.toNoun { dn with seek := seekSet dn data.core pmF oldF })
        (C dark (C less (dBase regsNoun K kon sb x id data out gen)))))) F := by
  have hmc := msg_ca_gate ana dn.seek data.seek
  have hpf := rd_pf_run X hX
  by_cases h1 : dn.less = data.less ∧ pmF = oldF ∧ dn.map = data.map ∧ dn.indi = data.indi
  · by_cases h2 : dn.seek = data.seek
    · simp (disch := ffar_disch) [seekSet, FDatum.core, h1, h2, hpf, hp, ho, dBase, rdSeek, rdPfGate, nock_exec,
        hcf, hK, sock_toNoun_iff, cape_toNoun_iff, FDatum.toNoun]
    · simp (disch := ffar_disch) [seekSet, FDatum.core, h1, h2, hpf, hp, ho, hmc, dBase, rdSeek, rdPfGate,
        nock_exec, hcf, hK, sock_toNoun_iff, cape_toNoun_iff, FDatum.toNoun, msg_ca_arm_at, msg_ca_arm]
  · have h1' : ¬ (dn.less = data.less ∧ pmF = oldF ∧ dn.map = data.map ∧ dn.indi = data.indi) := h1
    -- the Nock compares `[(pf data-new) indi.data-new]`, a cell whose head is the triple of `pf`
    have h1'' : ¬ ((dn.less = data.less ∧ pmF = oldF ∧ dn.map = data.map) ∧ dn.indi = data.indi) := fun h =>
      h1 ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
    simp (disch := ffar_disch) [seekSet, FDatum.core, h1', h1'', hpf, hp, ho, dBase, rdSeek, rdPfGate, nock_exec,
      hcf, hK, sock_toNoun_iff, cape_toNoun_iff, FDatum.toNoun]

/-- Whether the entry changed for its callers: `less-code`, `prod`, `map`,
`indi` or `seek`. -/
def chgOf (dn : FDatum FinMap) (old : Datum) : Bool :=
  decide ((dn.less, dn.prod, dn.map, dn.indi, dn.seek) ≠ (old.less, old.prod, old.map, old.indi, old.seek))

/-- The state that `+run` returns, from the state of `fol-loop`'s `gen` with
`moved` set, and the new datum. -/
noncomputable def runSt (id : Ident) (st : SkaState FinMap R) (dn : FDatum FinMap) (chg : Bool) :
    SkaState FinMap R :=
  let tk := st.tick + 1
  { st with tick := tk,
            ticks := Treap.put st.ticks id (tk, if chg then tk else (Treap.gut st.ticks id (0, 0)).2),
            g := Treap.put st.g id dn,
            caps := match dn.less with
                    | Sock.void => st.caps
                    | Sock.mk c _ => Treap.put st.caps id.2 (Ca.uni (Treap.gut st.caps id.2 Cape.no) c) }

/-- The noun of a result of `+run`: `[[low back changed] st]`. -/
noncomputable def runNoun (regsNoun : R → Noun) (r : (Nat × Bool × Bool) × SkaState FinMap R) : Noun :=
  C (C (A r.1.1) (C (flag r.1.2.1) (flag r.1.2.2))) (r.2.toNoun regsNoun)

include hcf in
/-- `changed`: the comparison of the new datum with the old one. -/
theorem run_datum_changed (X : Noun) (gen : GenS FinMap R) (dn : FDatum FinMap) (pm dark less F : Noun) :
    nockW c (C (rdPfGate X) (C pm (C dn.toNoun (C dark (C less (dBase regsNoun K kon sb x id data out gen))))))
      (C (A 8) (C rdChanged F))
    = nockW c (C (flag (chgOf dn data.core)) (C (rdPfGate X) (C pm (C dn.toNoun (C dark (C less
        (dBase regsNoun K kon sb x id data out gen))))))) F := by
  by_cases h1 : dn.less = data.less ∧ dn.prod = data.prod ∧ dn.map = data.map ∧ dn.indi = data.indi ∧
      dn.seek = data.seek
  · have hc : chgOf dn data.core = false := by
      simp [chgOf, FDatum.core, h1]
    rw [hc]
    simp (disch := ffar_disch) [h1, dBase, rdChanged, nock_exec, hcf, sock_toNoun_iff, cape_toNoun_iff,
      FDatum.toNoun, flag]
  · have hc : chgOf dn data.core = true := by
      simp only [chgOf, FDatum.core, decide_eq_true_eq, ne_eq, Prod.mk.injEq]; exact h1
    have h1' : ¬ (dn.less = data.less ∧ dn.prod = data.prod ∧ dn.map = data.map ∧ dn.indi = data.indi ∧
      dn.seek = data.seek) := h1
    rw [hc]
    simp (disch := ffar_disch) [h1', dBase, rdChanged, nock_exec, hcf, sock_toNoun_iff, cape_toNoun_iff,
      FDatum.toNoun, flag]

include hcf hK in
/-- `changed`, the tick, `ticks` and the write of the datum into `g`. -/
theorem run_datum_end (X : Noun) (gen : GenS FinMap R) (dn : FDatum FinMap) (pm dark less : Noun) :
    nockW c (C (rdPfGate X) (C pm (C dn.toNoun (C dark (C less (dBase regsNoun K kon sb x id data out gen))))))
      (C (A 8) (C rdChanged (C (A 7) (C rdTick (C (A 7) (C rdTicks rdFin))))))
    = some (runNoun regsNoun ((gen.low, gen.back, chgOf dn data.core),
        runSt id gen.st dn (chgOf dn data.core))) := by
  have hl2 := K_layer2 hK
  obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  have hgu : nock (C by.gut.battery (C (C (identNoun id) (C (A 0) (A 0)))
      (C by.battery (C (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks) layer2)))) by.gut.battery
      = some (C (A ((Treap.get ticks id).getD (0, 0)).1) (A ((Treap.get ticks id).getD (0, 0)).2)) :=
    gut_finMap layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
      (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks id (0, 0)
  have hpt : ∀ v : Nat × Nat, nock (C by.put.battery (C (C (identNoun id) (C (A v.1) (A v.2)))
      (C by.battery (C (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks) layer2)))) by.put.battery
      = some (Treap.toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) (Treap.put ticks id v)) := fun v =>
    put_gate layer2 gorIn_morIn_layer2 _ _ _ _ (FinMap.putF_toNoun (fun p : Nat × Nat => C (A p.1) (A p.2)) ticks id v)
  have hpg : nock (C by.put.battery (C (C (identNoun id) dn.toNoun)
      (C by.battery (C (Treap.toNoun FDatum.toNoun g) layer2)))) by.put.battery
      = some (Treap.toNoun FDatum.toNoun (Treap.put g id dn)) :=
    put_gate layer2 gorIn_morIn_layer2 _ _ _ _ (FinMap.putF_toNoun FDatum.toNoun g id dn)
  have hlib := K_lib hK
  have hcg : nock (C by.gut.battery (C (C id.2 (A 1)) (C by.battery (C (Treap.toNoun Cape.toNoun caps) layer2))))
      by.gut.battery = some (Treap.gut caps id.2 Cape.no).toNoun :=
    gut_finMap layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ Cape.toNoun caps id.2 Cape.no
  have hcp : ∀ v : Cape, nock (C by.put.battery (C (C id.2 v.toNoun)
      (C by.battery (C (Treap.toNoun Cape.toNoun caps) layer2)))) by.put.battery
      = some (Treap.toNoun Cape.toNoun (Treap.put caps id.2 v)) := fun v =>
    put_gate layer2 gorIn_morIn_layer2 _ _ _ _ (FinMap.putF_toNoun Cape.toNoun caps id.2 v)
  have hcu := fun c => ca_uni_pill (Treap.gut caps id.2 Cape.no) c
  have hsv : Sock.void.toNoun = A 0x64696f76 := rfl
  have hsm : ∀ c n, (Sock.mk c n).toNoun = C c.toNoun n := fun _ _ => rfl
  conv at hpg => lhs; simp only [FDatum.toNoun]
  simp only [Treap.gut] at hcu hcg
  rw [run_datum_changed c hcf regsNoun K kon sb x id data out]
  cases hc : chgOf dn data.core
  all_goals
    have hp1 := hpt (tick + 1, ((Treap.get ticks id).getD (0, 0)).2)
    have hp2 := hpt (tick + 1, tick + 1)
    simp only at hp1 hp2
    cases hl : dn.less with
    | void =>
      rw [hl, hsv] at hpg
      simp (disch := ffar_disch) [hp1, hp2, hpg, hl, hsv, hgu, dBase, rdTick, rdTicks, rdFin, rdCaps, nock_exec, hcf,
        hl2, FDatum.toNoun, runNoun, runSt, SkaState.toNoun, folOutNoun, FolOut.toNoun, GenS.toNoun, flag,
        by.arm_at, by_arm, by.put.arm_at, put_arm, by.gut.arm_at, gut_arm, Treap.gut]
    | mk lc ln =>
      rw [hl, hsm] at hpg
      simp (disch := ffar_disch) [hp1, hp2, hpg, hl, hsm, hcg, hcp, hcu, hgu, hlib, ca.lib.arm_at, ca_lib_arm,
        ca.uni.arm_at, ca_uni_arm, dBase, rdTick, rdTicks, rdFin, rdCaps, nock_exec, hcf,
        hl2, FDatum.toNoun, runNoun, runSt, SkaState.toNoun, folOutNoun, FolOut.toNoun, GenS.toNoun, flag,
        by.arm_at, by_arm, by.put.arm_at, put_arm, by.gut.arm_at, gut_arm, Treap.gut]

/-! ## The datum construction, whole -/

theorem ins_of_has {m : FinMap Ident Unit} {k : Ident} (h : Treap.has m k = true) : Treap.ins m k = m := by
  apply Treap.ext
  intro j
  show Treap.get (Treap.put m k ()) j = _
  rw [Treap.get_put]
  by_cases e : j = k
  · subst e
    simp only [ite_true]
    simp only [Treap.has, Option.isSome_iff_exists] at h
    obtain ⟨u, hu⟩ := h
    rw [hu]
  · simp [e]

/-- The merge of the products in `+run`: `+msg-anno` when `id` is in `moved`,
else `+double-int`. -/
noncomputable def runPm (id : Ident) (data : FDatum FinMap) (out : FolOut) (gen : GenS FinMap R) : Anno :=
  mergeProd (Treap.has gen.st.moved id) out.prod ⟨data.prod, data.map⟩

/-- The new datum of `+run` before the two `=?`: the result of `fol-loop`
with the merged product. -/
noncomputable def runDn2 (id : Ident) (data : FDatum FinMap) (out : FolOut) (gen : GenS FinMap R) :
    FDatum FinMap :=
  let dn1 : FDatum FinMap := ⟨gen.callees, out.nomm, Ca.app (Ca.uni gen.want (darkOf data.less)) id.1,
    Ca.lack gen.indi (darkOf id.1),
    gen.seek, out.prod.sock, out.prod.src, gen.area⟩
  { dn1 with prod := (runPm id data out gen).sock, map := (runPm id data out gen).src }

/-- The new datum after the `=?` on `indi`. -/
noncomputable def runDn3 (id : Ident) (data : FDatum FinMap) (out : FolOut) (gen : GenS FinMap R)
    (pmF oldF : Sock) : FDatum FinMap :=
  { runDn2 id data out gen with
    indi := indiSet (runDn2 id data out gen) data.core (darkOf id.1) pmF oldF }

/-- The new datum of `+run`, piece by piece as the Hoon builds it; `pmF` and
`oldF` are the merged and the old product through `+fold-dark`. -/
noncomputable def runDn (id : Ident) (data : FDatum FinMap) (out : FolOut) (gen : GenS FinMap R)
    (pmF oldF : Sock) : FDatum FinMap :=
  { runDn3 id data out gen pmF oldF with
    seek := seekSet (runDn3 id data out gen pmF oldF) data.core pmF oldF }

/-- `moved` after the run. -/
noncomputable def runMoved (id : Ident) (data : FDatum FinMap) (out : FolOut) (gen : GenS FinMap R)
    (pmF oldF : Sock) : FinMap Ident Unit :=
  movedSet data.core (runPm id data out gen) pmF oldF id gen.st.moved

/-- What `runDatum` returns where the two calls of `+fold-dark` return `pmF`
and `oldF`. -/
def runRd (moved : Bool) (bus : Sock) (out : FolOut) (gen' : Gen) (old : Datum) (pmF oldF : Sock) :
    Datum × Bool × Bool :=
  let less := Ca.app (Ca.uni gen'.want (darkOf old.less)) bus
  let dark := darkOf bus
  let indi := Ca.lack gen'.indi dark
  let pm := mergeProd moved out.prod ⟨old.prod, old.map⟩
  let moved' := moved || (decide (old.prod ≠ Sock.void) && decide ((pmF, pm.src) ≠ (oldF, old.map)))
  let indi' :=
    if (less, pmF, pm.src) = (old.less, oldF, old.map) ∧ indi ≠ old.indi then
      Ca.lack (msgCa indi old.indi) dark
    else indi
  let seek' :=
    if (less, pmF, pm.src, indi') = (old.less, oldF, old.map, old.indi) ∧ gen'.seek ≠ old.seek then
      msgCa gen'.seek old.seek
    else gen'.seek
  let d : Datum := ⟨out.nomm, less, indi', seek', pm.sock, pm.src⟩
  (d, moved', decide ((d.less, d.prod, d.map, d.indi, d.seek) ≠ (old.less, old.prod, old.map, old.indi, old.seek)))

theorem runDatum_some {moved : Bool} {bus : Sock} {out : FolOut} {gen' : Gen} {old : Datum} {pmF oldF : Sock}
    (hp : foldDark (mergeProd moved out.prod ⟨old.prod, old.map⟩).sock = some pmF)
    (ho : foldDark old.prod = some oldF) :
    runDatum moved bus out gen' old = some (runRd moved bus out gen' old pmF oldF) := by
  unfold runDatum runRd
  simp only [hp, ho, Option.bind_some, Option.map_some]

theorem runDatum_none {moved : Bool} {bus : Sock} {out : FolOut} {gen' : Gen} {old : Datum}
    (h : foldDark (mergeProd moved out.prod ⟨old.prod, old.map⟩).sock = none ∨ foldDark old.prod = none) :
    runDatum moved bus out gen' old = none := by
  unfold runDatum
  rcases h with h | h
  · simp only [h, Option.bind_none]
  · cases e : foldDark (mergeProd moved out.prod ⟨old.prod, old.map⟩).sock
    · simp only [e, Option.bind_none]
    · simp only [e, h, Option.bind_some, Option.map_none]

theorem runMoved_eq (id : Ident) (data : FDatum FinMap) (out : FolOut) (gen : GenS FinMap R)
    (pmF oldF : Sock) :
    runMoved id data out gen pmF oldF
      = if (runRd (Treap.has gen.st.moved id) id.1 out gen.gen data.core pmF oldF).2.1
        then Treap.ins gen.st.moved id else gen.st.moved := by
  unfold runMoved movedSet runPm
  cases hm : Treap.has gen.st.moved id
  · by_cases hc : movedCond data.core (mergeProd false out.prod ⟨data.prod, data.map⟩) pmF oldF
    · rw [ite_eq_left hc, ite_eq_left]
      simp only [runRd, FDatum.core, Bool.false_or, Bool.and_eq_true]
      exact ⟨decide_eq_true hc.1, decide_eq_true hc.2⟩
    · rw [ite_eq_right hc, ite_eq_right]
      simp only [runRd, FDatum.core, Bool.false_or, Bool.and_eq_true]
      rintro ⟨h1, h2⟩
      exact hc ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  · rw [ins_of_has hm]
    split <;> split <;> rfl

/-- **The model's datum construction is the Hoon's, piece by piece**, where
the two calls of `+fold-dark` return. -/
theorem runEnd_eq (id : Ident) (data : FDatum FinMap) (out : FolOut) (gen : GenS FinMap R)
    (pmF oldF : Sock) (hp : foldDark (runPm id data out gen).sock = some pmF)
    (ho : foldDark data.prod = some oldF) :
    runEnd id data out gen = some ((gen.low, gen.back, chgOf (runDn id data out gen pmF oldF) data.core),
      runSt id { gen.st with moved := runMoved id data out gen pmF oldF } (runDn id data out gen pmF oldF)
        (chgOf (runDn id data out gen pmF oldF) data.core)) := by
  rw [runMoved_eq]
  have hrd := runDatum_some (moved := Treap.has gen.st.moved id) (bus := id.1) (out := out) (gen' := gen.gen)
    (old := data.core) (pmF := pmF) (oldF := oldF) hp ho
  cases hb : (runRd (Treap.has gen.st.moved id) id.1 out gen.gen data.core pmF oldF).2.1
  · simp only [runEnd, hrd, Option.map_some, hb, ite_false, Bool.false_eq_true]; rfl
  · simp only [runEnd, hrd, Option.map_some, hb, ite_true]; rfl

/-- The model's datum construction crashes where a call of `+fold-dark`
crashes. -/
theorem runEnd_none (id : Ident) (data : FDatum FinMap) (out : FolOut) (gen : GenS FinMap R)
    (h : foldDark (runPm id data out gen).sock = none ∨ foldDark data.prod = none) :
    runEnd id data out gen = none := by
  unfold runEnd
  rw [runDatum_none (moved := Treap.has gen.st.moved id) (bus := id.1) (out := out) (gen' := gen.gen)
    (old := data.core) h]
  rfl

include hcf hK in
/-- The datum construction crashes where a call of `+fold-dark` crashes: at
the test of `moved` where the old product is not `%void`, else at the `=?`
on `indi`. -/
theorem run_datum_crash (gen : GenS FinMap R) (dn : FDatum FinMap) (pm : Anno)
    (h : foldDark pm.sock = none ∨ foldDark data.prod = none) (dark less F : Noun) :
    nockW c (C pm.toNoun (C dn.toNoun (C dark (C less (dBase regsNoun K kon sb x id data out gen)))))
      (C (A 7) (C rdProd (C (A 7) (C rdMap (C (A 7) (C rdMoved (C (A 8) (C rdPf (C (A 7) (C rdIndi2 F))))))))))
    = none := by
  by_cases hv : data.prod = Sock.void
  · have hp : foldDark pm.sock = none := by
      rcases h with h | h
      · exact h
      · rw [hv] at h; exact absurd h (by simp [foldDark])
    rw [run_datum_moved_void c regsNoun K hK kon sb x id data out gen dn pm hv, run_datum_pf c]
    exact run_datum_indi_crash c hcf _ (dBase_ana regsNoun K hK kon sb x id data out gen _ _ _ _) _
      { dn with prod := pm.sock, map := pm.src } hp _ _
  · exact run_datum_moved_crash c hcf regsNoun K hK kon sb x id data out gen dn pm hv h dark less _

include hcf hK in
/-- **The datum construction of `+run`** (`runDatumF`) on the result of
`fol-loop`: the noun of `runEnd`, and a crash where `runEnd` is `none`. -/
theorem run_datum (gen : GenS FinMap R) :
    nockW c (dBase regsNoun K kon sb x id data out gen) runDatumF
      = (runEnd id data out gen).map (runNoun regsNoun) := by
  unfold runDatumF
  rw [run_datum_new c hcf regsNoun K hK kon sb x id data out, run_datum_pm c hcf regsNoun K hK kon sb x id data out]
  cases hp : foldDark (runPm id data out gen).sock with
  | none =>
    rw [runEnd_none id data out gen (Or.inl hp)]
    exact run_datum_crash c hcf regsNoun K hK kon sb x id data out _ _ (runPm id data out gen) (Or.inl hp) _ _ _
  | some pmF =>
    cases ho : foldDark data.prod with
    | none =>
      rw [runEnd_none id data out gen (Or.inr ho)]
      exact run_datum_crash c hcf regsNoun K hK kon sb x id data out _ _ (runPm id data out gen) (Or.inr ho) _ _ _
    | some oldF =>
      rw [runEnd_eq id data out gen pmF oldF hp ho]
      refine (run_datum_moved c hcf regsNoun K hK kon sb x id data out _ _ (runPm id data out gen) pmF oldF hp ho
        _ _ _).trans ?_
      refine (run_datum_pf c _ _).trans ?_
      refine (run_datum_indi c hcf regsNoun K hK kon sb x id data out _
        (dBase_ana regsNoun K hK kon sb x id data out _ _ _ _ _) _ (runDn2 id data out gen) pmF oldF hp ho
        _ _ _ _).trans ?_
      refine (run_datum_seek c hcf regsNoun K hK kon sb x id data out _
        (dBase_ana regsNoun K hK kon sb x id data out _ _ _ _ _) _ (runDn3 id data out gen pmF oldF) pmF oldF hp ho
        _ _ _ _).trans ?_
      exact run_datum_end c hcf regsNoun K hK kon sb x id data out _ _ (runDn id data out gen pmF oldF) _ _ _

end datum

/-! ## The battery of `+run` -/

/-- The state as `+run` counts the run. -/
def runSt0 (st : SkaState FinMap R) : SkaState FinMap R :=
  { st with stats := { st.stats with runs := st.stats.runs + 1 } }

/-- The rest of the trap's subject in `+run` on `[id index st]` in the
context `K`: `[kon [bus [data gate]]]`, with the old datum `data` and the gate of
`+run` on the counted state. -/
noncomputable def runTrapRest (regsNoun : R → Noun) (K : Noun) (id : Ident) (index : Nat)
    (st : SkaState FinMap R) : Noun :=
  C (Treap.gut st.kons id Cape.no).toNoun (C id.1.toNoun (C (Ana.gitG (runSt0 st).g id).toNoun
    (C ska_run.battery (C (C (identNoun id) (C (A index) ((runSt0 st).toNoun regsNoun))) K))))

/-- The subject of the battery of `+run`. -/
noncomputable def runSubj (regsNoun : R → Noun) (K : Noun) (id : Ident) (index : Nat)
    (st : SkaState FinMap R) : Noun :=
  C ska_run.battery (C (C (identNoun id) (C (A index) (st.toNoun regsNoun))) K)

set_option maxHeartbeats 1000000 in
/-- **One run of `+run`** over an evaluator `c` that is `nock` off `FFar`:
`Ana.runStep` with the calls of `fol-loop` made by `c` as `go`. -/
theorem run_stepW (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (id : Ident) (index : Nat)
    (st : SkaState FinMap R) (go : RunCtx → FolGoS FinMap R)
    (hgo : GoIsW c regsNoun (runTrapRest regsNoun K id index st) (go ⟨id, Treap.gut st.kons id Cape.no⟩)) :
    nockW c (runSubj regsNoun K id index st) ska_run.battery
      = (Ana.runStep go id index st).map (runNoun regsNoun) := by
  have h := hgo id.2 ⟨id.1, A 1⟩ none none false false (genInit index (runSt0 st))
  have hgg := git_g_pill (runSt0 st).g id
  have hcg : nock (C by.gut.battery (C (C (identNoun id) (A 1)) (C by.battery (C (Treap.toNoun Cape.toNoun st.kons) layer2))))
      by.gut.battery = some (Treap.gut st.kons id Cape.no).toNoun :=
    gut_finMap layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ Cape.toNoun st.kons id Cape.no
  have hl2 := K_layer2 hK
  unfold runSubj
  conv => lhs; arg 3; rw [ska_run_battery_eq]
  cases hg : go ⟨id, Treap.gut st.kons id Cape.no⟩ id.2 ⟨id.1, A 1⟩ none none false false (genInit index (runSt0 st)) with
  | none =>
    rw [hg] at h
    unfold folSubj runTrapRest at h
    simp only [genInit, GenS.toNoun, Cape.toNoun, unitNoun, flag, Anno.toNoun,
      Bool.false_eq_true, ite_false, Option.map_none, Option.map_some] at h
    rw [show Treap.setNoun (Treap.empty : FinMap CalleeEntry Unit) = A 0 from FinMap.setNoun_empty] at h
    obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
    obtain ⟨runs, passes, lateRuns, misses, culled, folds, fuel, tries, parts, waste⟩ := stats
    simp only [runSt0, SkaState.toNoun, Stats.toNoun] at h hgg hg hcg
    simp (disch := ffar_disch) [nock_exec, hcf, hK, h, hgg, hcg, hl2, rdKon, by.arm_at, by_arm, by.gut.arm_at, gut_arm, runFolF, git_g.arm_at, git_g_arm,
      SkaState.toNoun, Stats.toNoun, Ana.runStep, runSt0, hg]
  | some r =>
    obtain ⟨out, gen⟩ := r
    rw [hg] at h
    unfold folSubj runTrapRest at h
    simp only [genInit, GenS.toNoun, Cape.toNoun, unitNoun, flag, Anno.toNoun,
      Bool.false_eq_true, ite_false, Option.map_none, Option.map_some] at h
    rw [show Treap.setNoun (Treap.empty : FinMap CalleeEntry Unit) = A 0 from FinMap.setNoun_empty] at h
    have hd := run_datum c hcf regsNoun K hK (Treap.gut st.kons id Cape.no).toNoun ska_run.battery (C (A index) ((runSt0 st).toNoun regsNoun)) id
      (Ana.gitG (runSt0 st).g id) out gen
    unfold dBase at hd
    obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
    obtain ⟨runs, passes, lateRuns, misses, culled, folds, fuel, tries, parts, waste⟩ := stats
    simp only [runSt0, SkaState.toNoun, Stats.toNoun, Anno.toNoun] at h hgg hd hg hcg
    simp (disch := ffar_disch) [nock_exec, hcf, hK, h, hgg, hcg, hl2, rdKon, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hd, runFolF, git_g.arm_at, git_g_arm,
      SkaState.toNoun, Stats.toNoun, Ana.runStep, runSt0, hg]

/-- The layout facts of `FolLoopConv.lean` for the rest of the trap's
subject that the battery of `+run` builds. -/
theorem runTrapRest_ana (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana) (id : Ident)
    (index : Nat) (st : SkaState FinMap R) :
    slot? 1023 (runTrapRest regsNoun K id index st) = some ana ∧
      slot? 63 (runTrapRest regsNoun K id index st) = some K ∧
      RestIs ⟨id, Treap.gut st.kons id Cape.no⟩ (runTrapRest regsNoun K id index st) := by
  unfold runTrapRest
  constructor
  · have e : slot? 1023 (C (Treap.gut st.kons id Cape.no).toNoun (C id.1.toNoun (C (Ana.gitG (runSt0 st).g id).toNoun (C ska_run.battery
        (C (C (identNoun id) (C (A index) ((runSt0 st).toNoun regsNoun))) K))))) = slot? 31 K := by
      simp [nock_exec]
    rw [e, hK]
  · refine ⟨by simp [nock_exec], by simp [nock_exec], ?_⟩
    simp [nock_exec, identNoun]

end Compiler
end Formalization
