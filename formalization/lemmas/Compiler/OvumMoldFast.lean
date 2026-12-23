import lemmas.Compiler.OvumMold
import lemmas.Total.FastPoke

/-!
# The mold `ovum` on a `%fast`: what it accepts (track CC, run one, 2026-12-23)

`+validate-ovum` slams the mold `ovum` on a `%fast` (`;;(ovum n)`, Hoon 9881; the mold: `[%fast reset=? p=(list
[pax=(lest knot) =sock])]`, Hoon 9862).  `mold_fast` (`OvumMold.lean`) follows the flag.  Here the list `p`, by
hand on the Nock of the pill: the mold's branch for `%fast` builds `(list E)` for the gate `E` of the element mold
(`elemBat`, a sub-noun of `ovumBat`: `ovumBat_elem`) and slams it on `p`; `E` slams `(lest knot)` on the path and
the mold `sock` on the template; `sock` slams `cape`.  The arms of the library it calls, each cut out of the pill's
`vcore` by a `kernel_rfl` equation on the axis that the Nock itself uses:

| arm | where the Nock finds it | noun |
|---|---|---|
| `list` | arm 1407 of the core at axis 524287 of `vcore` (`k16`) | `listArm`: builder `lbBat`, mold `listBat` |
| `lest` | arm 1406 of `k16` | `lestArm`: builder `lsbBat`, mold `lestBat` |
| `knot` | arm 48893 of the core at axis 262143 (`k15`) | `gateArmS (A 0) knotBat` |
| `sock` | arm 11 of the core at axis 511 (`k11`) | `gateArmS (C (A 1) (A 0)) sockBat` |
| `cape` | arm 10 of `k11` | `gateArmS (A 1) capeBat` |

THE RUNS (each an equation of options, by induction on the noun, in the manner of `vcape_run`):

* `capeM_run`: the mold `cape` is `(Cape.ofNoun? n).map Cape.toNoun`;
* `sockM_run`: the mold `sock` is `(sockOfNoun? n).map Sock.toNoun`;
* `knotM_run`: the mold `knot` returns an atom and crashes on a cell;
* `listM_run`, `lestM_run`: `(list item)` and `(lest item)` for ANY item gate `[ibat isam ictx]` whose battery
  computes `f`: `listMap f`, `lestMap f` (the recursion of `list` rebuilds the mold from arm 1407 of its context);
* `elemM_run`: the element mold; **`mold_fast_run`**: the mold `ovum` on `[%fast flag p]`.

THE SHAPE: `fastShape p` (`listOk elemOk`: a null-terminated list of cells `[pax tem]`, `pax` a non-empty
null-terminated list of atoms (`isLest`), `tem` the noun of a sock (`sockOfNoun?`)).  These are the tests of the
model's roll (`Total.fastRoll`), element by element; the Hoon makes them on the whole list first.

* **`mold_fast_shape`**, **`vovum_fast_run`**: on `[%fast flag p]` the mold, and `+validate-ovum`, return the
  noun itself where `fastShape p`, and do not return elsewhere;
* **`pokeN_fast_shape`**: THE MOLD'S REFUSAL: the pill's `+poke` does not return on a `%fast` whose list is ill
  shaped, at every core with `CorIn`;
* `fastRoll_shape`: the model's roll returns on well shaped lists only (the model is `none` wherever the mold
  refuses).
NAMES.  Everything is in the namespace `Formalization.Compiler.FastM`: `lemmas/Compiler/ListMold.lean` (on the path of
`lemmas/Assembly.lean`) has `Compiler.listArm` for the same noun, with `mold_run` for the list mold at `layer1`,
and `lemmas/Compiler/PokeLinkFast.lean` (track P, the OLD encoding of the state, not on the audit path) has
`omBat_fast`, the same fact as `mold_fast_shape` over a predicate `FastListN`, with `lestArm`, `knotBat`, `sockBat`,
`capeBat` of its own.  This file imports neither (it stands on `OvumMold.lean` and the model of the roll only).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Formalization
namespace Compiler
namespace FastM

open Nock Pill SkaModel Hoon Formalization.SkaModel.Total

/-! ## The nouns -/

def idBat : Noun :=
  C (A 8) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))

def listBat : Noun :=
  C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (C (A 8) (C (C (A 0) (A 30)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 0) (A 0)))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))

def lbBat : Noun :=
  C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) listBat) (C (A 0) (A 1))))

def listArm : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) idBat) (C (A 0) (A 1))))) (C (C (A 1) lbBat) (C (A 0) (A 1))))

def lestBat : Noun :=
  C (A 8) (C (C (C (A 8) (C (C (A 0) (A 30)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))

def lsbBat : Noun :=
  C (A 8) (C (C (C (A 0) (A 26)) (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 0) (A 6))))) (C (C (A 1) lestBat) (C (A 0) (A 1))))

def lestArm : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) idBat) (C (A 0) (A 1))))) (C (C (A 1) lsbBat) (C (A 0) (A 1))))

def knotBat : Noun :=
  C (A 8) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 6)) (C (A 0) (A 0))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))

def sockBat : Noun :=
  C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 0) (A 13))) (C (A 6) (C (C (A 5) (C (C (A 0) (A 6)) (C (A 1) (A 0x64696f76)))) (C (C (A 1) (A 0x64696f76)) (C (A 0) (A 0)))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))

def capeBat : Noun :=
  C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) (C (A 0) (A 0))))))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))

def elemBat : Noun :=
  C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 0xbefd) (C (A 0) (A 0x3ffff))))))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 11) (C (A 0) (A 511)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))

/-- A gate arm with the bunt `sam` of its sample: `[8 [1 sam] [1 bat] 0 1]`. -/
def gateArmS (sam bat : Noun) : Noun := C (A 8) (C (C (A 1) sam) (C (C (A 1) bat) (C (A 0) (A 1))))

/-- The core of `list` and `lest` (`s16`), of `knot` (`s15`), of `sock` and `cape` (`s11`), at the axes of `vcore`
that the Nock of the mold uses. -/
def k16 : Noun := (slot? 524287 vcore).getD (A 0)
def k15 : Noun := (slot? 262143 vcore).getD (A 0)
def k11 : Noun := (slot? 511 vcore).getD (A 0)

theorem vcore_k16 : slot? 524287 vcore = some k16 := by kernel_rfl
theorem vcore_k15 : slot? 262143 vcore = some k15 := by kernel_rfl
theorem vcore_k11 : slot? 511 vcore = some k11 := by kernel_rfl
theorem k16_list : slot? 1407 k16 = some listArm := by kernel_rfl
theorem k16_lest : slot? 1406 k16 = some lestArm := by kernel_rfl
theorem k15_knot : slot? 48893 k15 = some (gateArmS (A 0) knotBat) := by kernel_rfl
theorem k11_sock : slot? 11 k11 = some (gateArmS (C (A 1) (A 0)) sockBat) := by kernel_rfl
theorem k11_cape : slot? 10 k11 = some (gateArmS (A 1) capeBat) := by kernel_rfl

/-- The battery of the element mold is a sub-noun of the battery of the mold `ovum`. -/
theorem ovumBat_elem : ovumBat =
    C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6c6c7566)) (C (A 0) (A 12)))) (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 0x6c6c7566)))) (C (C (A 1) (A 0x6c6c7566)) (C (A 0) (A 0))))) (C (C (A 0) (A 26)) (C (C (A 0) (A 54)) (C (A 0) (A 55))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x7374656a)) (C (A 0) (A 12)))) (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 0x7374656a)))) (C (C (A 1) (A 0x7374656a)) (C (A 0) (A 0))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 348) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 383) (C (A 0) (A 127)))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 1367) (C (A 0) (A 15)))))))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x65726964)) (C (A 0) (A 12)))) (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 0x65726964)))) (C (C (A 1) (A 0x65726964)) (C (A 0) (A 0))))) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 382) (C (A 0) (A 127)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 27)))) (C (C (A 1) (A 1)) (C (A 0) (A 0)))))))))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 0x74736166)))) (C (C (A 1) (A 0x74736166)) (C (A 0) (A 0))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 26)))) (C (C (A 1) (A 1)) (C (A 0) (A 0)))))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 0) (A 0)) (C (A 1) (A 0)))) (C (C (A 1) elemBat) (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))))))))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6))))) := by
  kernel_rfl

/-! ## The arms build their gates -/

theorem gateArmS_run (sam bat c : Noun) : nock c (gateArmS sam bat) = some (C bat (C sam c)) := by
  unfold gateArmS; simp [nock_exec]

/-- The arm `list` builds the builder gate, its sample the bunt of an item mold. -/
theorem listArm_run (c : Noun) : nock c listArm = some (C lbBat (C (C idBat (C (A 0) c)) c)) := by
  unfold listArm; simp [nock_exec]

theorem lestArm_run (c : Noun) : nock c lestArm = some (C lsbBat (C (C idBat (C (A 0) c)) c)) := by
  unfold lestArm; simp [nock_exec]

/-- The builder of `list` on its core: the mold gate, with the bunt `~`. -/
theorem lbBat_run (s : Noun) : nock s lbBat = some (C listBat (C (A 0) s)) := by
  unfold lbBat; simp [nock_exec]

/-- The builder of `lest` on its core, the item a gate: the mold gate, with the bunt `[bunt.item ~]`. -/
theorem lsbBat_run {c16 : Noun} (h : slot? 1407 c16 = some listArm) (ibat isam ictx : Noun) :
    nock (C lsbBat (C (C ibat (C isam ictx)) c16)) lsbBat =
      some (C lestBat (C (C isam (A 0)) (C lsbBat (C (C ibat (C isam ictx)) c16)))) := by
  nock_open lsbBat
  simp [nock_exec, h, listArm_run, lbBat_run]

/-! ## The molds `cape`, `sock`, `knot` -/

/-- **The mold `cape`** returns its sample where it is the noun of a cape, and crashes elsewhere. -/
theorem capeM_run {c : Noun} (hc : slot? 10 c = some (gateArmS (A 1) capeBat)) : ∀ n : Noun,
    nock (C capeBat (C n c)) capeBat = (Cape.ofNoun? n).map Cape.toNoun
  | Noun.atom a => by
    nock_open capeBat
    rcases Nat.lt_or_ge a 2 with h | h
    · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
        simp [nock_exec, Cape.ofNoun?, Cape.toNoun]
    · have h1 : ¬ (1 = a) := by omega
      have h0 : ¬ (0 = a) := by omega
      have h2 : Cape.ofNoun? (A a) = none := by
        match a, h with
        | a + 2, _ => rfl
      simp [nock_exec, h1, h0, h2]
  | Noun.cell h t => by
    have ih1 := capeM_run hc h
    have ih2 := capeM_run hc t
    nock_open capeBat
    simp only [nock_exec, hc, gateArmS_run, ih1, ih2]
    cases e1 : Cape.ofNoun? h <;> cases e2 : Cape.ofNoun? t <;>
      simp [Cape.ofNoun?, e1, e2, Cape.toNoun, nock_exec]

/-- **The mold `sock`** returns its sample where it is the noun of a sock, and crashes elsewhere. -/
theorem sockM_run {c : Noun} (hc : slot? 10 c = some (gateArmS (A 1) capeBat)) : ∀ n : Noun,
    nock (C sockBat (C n c)) sockBat = (sockOfNoun? n).map Sock.toNoun
  | Noun.atom a => by
    nock_open sockBat
    by_cases ha : a = 0x64696f76
    · subst ha
      simp [nock_exec, sockOfNoun?, Sock.toNoun, Tag.void]
    · simp [nock_exec, sockOfNoun?, Tag.void, ha]
  | Noun.cell h t => by
    nock_open sockBat
    simp only [nock_exec, hc, gateArmS_run, capeM_run hc]
    cases e : Cape.ofNoun? h <;> simp [sockOfNoun?, e, Sock.toNoun, nock_exec]

/-- The mold `knot` (`@ta`): an atom. -/
def knotF : Noun → Option Noun
  | Noun.atom a => some (A a)
  | Noun.cell _ _ => none

theorem knotM_run (c : Noun) : ∀ n : Noun, nock (C knotBat (C n c)) knotBat = knotF n
  | Noun.atom a => by
    nock_open knotBat
    simp [nock_exec, knotF]
  | Noun.cell h t => by
    nock_open knotBat
    simp [nock_exec, knotF]

/-! ## The molds `(list item)` and `(lest item)` -/

/-- The product of `(list item)` where the item mold computes `f`. -/
def listMap (f : Noun → Option Noun) : Noun → Option Noun
  | Noun.atom v => if v = 0 then some (A 0) else none
  | Noun.cell h t => (f h).bind fun h' => (listMap f t).map fun t' => C h' t'

/-- The product of `(lest item)` where the item mold computes `f`. -/
def lestMap (f : Noun → Option Noun) : Noun → Option Noun
  | Noun.atom _ => none
  | Noun.cell h t => (f h).bind fun h' => (listMap f t).map fun t' => C h' t'

/-- **The mold `(list item)`**, for an item gate `[ibat isam ictx]` whose battery computes `f`, in a builder whose
context has the arm `list` at 1407 (the mold of the tail is rebuilt from it). -/
theorem listM_run {c16 ibat isam ictx : Noun} (h : slot? 1407 c16 = some listArm) {f : Noun → Option Noun}
    (hf : ∀ x, nock (C ibat (C x ictx)) ibat = f x) : ∀ x : Noun,
    nock (C listBat (C x (C lbBat (C (C ibat (C isam ictx)) c16)))) listBat = listMap f x
  | Noun.atom a => by
    nock_open listBat
    by_cases ha : a = 0
    · subst ha
      simp [nock_exec, listMap]
    · have h0 : ¬ (0 = a) := fun e => ha e.symm
      simp [nock_exec, listMap, ha, h0]
  | Noun.cell hd tl => by
    have ih := listM_run (isam := isam) h hf tl
    nock_open listBat
    simp only [nock_exec, h, listArm_run, lbBat_run, hf, ih]
    cases e1 : f hd <;> cases e2 : listMap f tl <;> simp [listMap, e1, e2, nock_exec]

/-- **The mold `(lest item)`**, likewise. -/
theorem lestM_run {c16 ibat isam ictx : Noun} (h : slot? 1407 c16 = some listArm) {f : Noun → Option Noun}
    (hf : ∀ x, nock (C ibat (C x ictx)) ibat = f x) : ∀ x : Noun,
    nock (C lestBat (C x (C lsbBat (C (C ibat (C isam ictx)) c16)))) lestBat = lestMap f x
  | Noun.atom a => by
    nock_open lestBat
    simp [nock_exec, lestMap]
  | Noun.cell hd tl => by
    have ht := listM_run (isam := isam) h hf tl
    nock_open lestBat
    simp only [nock_exec, h, listArm_run, lbBat_run, hf, ht]
    cases e1 : f hd <;> cases e2 : listMap f tl <;> simp [lestMap, e1, e2, nock_exec]

/-! ## The element mold `[pax=(lest knot) =sock]` and the mold `ovum` on a `%fast` -/

/-- The product of the element mold. -/
def elemF : Noun → Option Noun
  | Noun.atom _ => none
  | Noun.cell pax tem =>
    (lestMap knotF pax).bind fun p' => ((sockOfNoun? tem).map Sock.toNoun).map fun s' => C p' s'

/-- **The element mold**, on the pill's `vcore`. -/
theorem elemM_run : ∀ x : Noun, nock (C elemBat (C x vcore)) elemBat = elemF x
  | Noun.atom a => by
    nock_open elemBat
    simp [nock_exec, vcore_k16, k16_lest, lestArm_run, vcore_k15, k15_knot, gateArmS_run, lsbBat_run k16_list,
      elemF]
  | Noun.cell pax tem => by
    have h1 := lestM_run (isam := A 0) k16_list (knotM_run k15) pax
    have h2 := sockM_run k11_cape tem
    nock_open elemBat
    simp only [nock_exec, vcore_k16, k16_lest, lestArm_run, vcore_k15, k15_knot, gateArmS_run,
      lsbBat_run k16_list, h1, vcore_k11, k11_sock, h2]
    cases e1 : lestMap knotF pax <;> cases e2 : sockOfNoun? tem <;> simp [elemF, e1, e2, nock_exec]

/-- The mold `(list E)` of the pill, `E` the gate of the element mold with any sample. -/
theorem listElem_run (isam : Noun) (p : Noun) :
    nock (C listBat (C p (C lbBat (C (C elemBat (C isam vcore)) k16)))) listBat = listMap elemF p :=
  listM_run k16_list elemM_run p

/-- **The mold `ovum` on `[%fast flag p]`**: the list mold on `p`. -/
theorem mold_fast_run (r : Bool) (p : Noun) :
    slamAt vcore 685 (C (A Tag.fast) (C (flag r) p)) =
      (listMap elemF p).map fun p' => C (A Tag.fast) (C (flag r) p') := by
  rw [slamAt_mold]
  conv => lhs; arg 2; rw [ovumBat_elem]
  cases r <;> cases e : listMap elemF p <;>
    simp [nock_exec, Tag.fast, flag, vcore_k16, k16_list, listArm_run, lbBat_run, listElem_run, e]

/-! ## The shape -/

/-- A mold that returns its sample where a test holds and crashes elsewhere. -/
def moldOf (ok : Noun → Bool) (x : Noun) : Option Noun := if ok x then some x else none

/-- A null-terminated list whose elements pass `ok`. -/
def listOk (ok : Noun → Bool) : Noun → Bool
  | Noun.atom v => v == 0
  | Noun.cell h t => ok h && listOk ok t

/-- A non-empty null-terminated list whose elements pass `ok`. -/
def lestOk (ok : Noun → Bool) : Noun → Bool
  | Noun.atom _ => false
  | Noun.cell h t => ok h && listOk ok t

def isAtomB : Noun → Bool
  | Noun.atom _ => true
  | Noun.cell _ _ => false

theorem listMap_moldOf (ok : Noun → Bool) : ∀ x : Noun, listMap (moldOf ok) x = moldOf (listOk ok) x
  | Noun.atom v => by
    by_cases h : v = 0
    · subst h; simp [listMap, moldOf, listOk]
    · simp [listMap, moldOf, listOk, h]
  | Noun.cell h t => by
    rw [listMap, listMap_moldOf ok t]
    by_cases h1 : ok h = true <;> by_cases h2 : listOk ok t = true <;> simp [moldOf, listOk, h1, h2]

theorem lestMap_moldOf (ok : Noun → Bool) : ∀ x : Noun, lestMap (moldOf ok) x = moldOf (lestOk ok) x
  | Noun.atom v => by simp [lestMap, moldOf, lestOk]
  | Noun.cell h t => by
    rw [lestMap, listMap_moldOf ok t]
    by_cases h1 : ok h = true <;> by_cases h2 : listOk ok t = true <;> simp [moldOf, lestOk, h1, h2]

theorem knotF_moldOf : knotF = moldOf isAtomB := by
  funext x
  cases x <;> simp [knotF, moldOf, isAtomB]

theorem isKnots_listOk : ∀ x : Noun, isKnots x = listOk isAtomB x
  | Noun.atom v => by simp [isKnots, listOk]
  | Noun.cell (Noun.atom a) t => by simp [isKnots, listOk, isAtomB, isKnots_listOk t]
  | Noun.cell (Noun.cell _ _) t => by simp [isKnots, listOk, isAtomB]

theorem isLest_lestOk : ∀ x : Noun, isLest x = lestOk isAtomB x
  | Noun.atom v => by simp [isLest, lestOk]
  | Noun.cell (Noun.atom a) t => by simp [isLest, lestOk, isAtomB, isKnots_listOk t]
  | Noun.cell (Noun.cell _ _) t => by simp [isLest, lestOk, isAtomB]

/-- The noun of a sock, read back, is the noun. -/
theorem sockOfNoun?_some {n : Noun} {s : Sock} (h : sockOfNoun? n = some s) : s.toNoun = n := by
  cases n with
  | atom v =>
    simp only [sockOfNoun?] at h
    split at h
    · rename_i hv
      cases h
      rw [hv]
      rfl
    · cases h
  | cell c d =>
    simp only [sockOfNoun?, Option.map_eq_some_iff] at h
    obtain ⟨c', hc, rfl⟩ := h
    simp [Sock.toNoun, cape_ofNoun_toNoun hc]

/-- The test of the element mold: `[pax tem]`, a path and the noun of a sock. -/
def elemOk : Noun → Bool
  | Noun.atom _ => false
  | Noun.cell pax tem => isLest pax && (sockOfNoun? tem).isSome

theorem elemF_moldOf : elemF = moldOf elemOk := by
  funext x
  cases x with
  | atom v => simp [elemF, moldOf, elemOk]
  | cell pax tem =>
    rw [elemF, knotF_moldOf, lestMap_moldOf]
    unfold moldOf
    rw [← isLest_lestOk]
    cases hs : sockOfNoun? tem with
    | none => by_cases hl : isLest pax = true <;> simp [elemOk, hs, hl]
    | some s =>
      by_cases hl : isLest pax = true <;> simp [elemOk, hs, hl, sockOfNoun?_some hs]

/-- **THE SHAPE THAT THE MOLD ACCEPTS** at the list of a `%fast`: `(list [pax=(lest knot) =sock])`. -/
def fastShape : Noun → Bool := listOk elemOk

theorem fastShape_atom (v : Nat) : fastShape (Noun.atom v) = (v == 0) := rfl

theorem fastShape_cell (h t : Noun) : fastShape (Noun.cell h t) = (elemOk h && fastShape t) := rfl

theorem listMap_elemF (p : Noun) : listMap elemF p = if fastShape p then some p else none := by
  rw [elemF_moldOf, listMap_moldOf]
  rfl

/-- **The mold `ovum` on `[%fast flag p]`** returns the noun where the list is well shaped, and does not return
elsewhere. -/
theorem mold_fast_shape (r : Bool) (p : Noun) :
    slamAt vcore 685 (C (A Tag.fast) (C (flag r) p)) =
      if fastShape p then some (C (A Tag.fast) (C (flag r) p)) else none := by
  rw [mold_fast_run, listMap_elemF]
  split <;> rfl

/-! ## `+validate-ovum` and the poke -/

/-- `+validate-ovum` on a `%fast` is the mold, on every context. -/
theorem vovum_fast (c tl : Noun) :
    nock (C vovumBat (C (C (A Tag.fast) tl) c)) vovumBat = slamAt c 685 (C (A Tag.fast) tl) := by
  nock_open vovumBat
  simp [nock_exec, Tag.fast, slamAt]

/-- **`+validate-ovum` on a `%fast`**, on the pill's `vcore`: the ovum where its list is well shaped. -/
theorem vovum_fast_run (r : Bool) (p : Noun) :
    nock (C vovumBat (C (Ovum.fast r p).toNoun vcore)) vovumBat =
      if fastShape p then some (Ovum.fast r p).toNoun else none := by
  rw [Ovum.toNoun, vovum_fast, mold_fast_shape]

/-- **THE MOLD'S REFUSAL AT `%fast`**: the pill's `+poke` does not return on a `%fast` whose list is not a `(list
[pax=(lest knot) =sock])`, on every core with `CorIn`: `+validate-ovum` runs first (`pokeN_validates`). -/
theorem pokeN_fast_shape {cr : Noun} (hc : CorIn cr) (r : Bool) {p : Noun} (h : fastShape p = false) :
    pokeN cr (Ovum.fast r p).toNoun = none := by
  cases hp : pokeN cr (Ovum.fast r p).toNoun with
  | none => rfl
  | some x =>
    obtain ⟨v, hv⟩ := pokeN_validates hc hp
    rw [vovum_fast_run, h] at hv
    cases hv

/-! ## The model's roll -/

/-- **The model's roll returns on well shaped lists only**: its tests are the mold's, element by element. -/
theorem fastRoll_shape : ∀ (p : Noun) (reg reg' : Regs), fastRoll p reg = some reg' → fastShape p = true
  | Noun.atom v, reg, reg', h => by
    simp only [fastRoll] at h
    split at h
    · rename_i hv
      simp [fastShape_atom, hv]
    · cases h
  | Noun.cell (Noun.atom _) _, _, _, h => by simp [fastRoll] at h
  | Noun.cell (Noun.cell pax tem) rest, reg, reg', h => by
    simp only [fastRoll] at h
    split at h
    · rename_i hl
      obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨reg1, -, h⟩ := Option.bind_eq_some_iff.mp h
      rw [fastShape_cell, fastRoll_shape rest reg1 reg' h]
      simp [elemOk, hl, hk]
    · cases h

/-- The roll is `none` on an ill shaped list. -/
theorem fastRoll_ill {p : Noun} (h : fastShape p = false) (reg : Regs) : fastRoll p reg = none := by
  cases e : fastRoll p reg with
  | none => rfl
  | some r => rw [fastRoll_shape p reg r e] at h; cases h

/-- **Where the roll is `none` on a well shaped list, a registration is**: the elements before it register (from
`reg` on), and `+register-template` of that element is `none`; the elements after it are well shaped. -/
inductive FailsAt : Noun → Regs → Prop
  | here {pax tem rest : Noun} {reg : Regs} {k : Sock} : isLest pax = true → sockOfNoun? tem = some k →
      registerTemplateN pax k (A 0) reg = none → fastShape rest = true → FailsAt (C (C pax tem) rest) reg
  | there {pax tem rest : Noun} {reg reg' : Regs} {k : Sock} : isLest pax = true → sockOfNoun? tem = some k →
      registerTemplateN pax k (A 0) reg = some reg' → FailsAt rest reg' → FailsAt (C (C pax tem) rest) reg

theorem fastRoll_failsAt : ∀ (p : Noun) (reg : Regs), fastShape p = true → fastRoll p reg = none → FailsAt p reg
  | Noun.atom v, reg, hs, h => by
    simp only [fastShape_atom, beq_iff_eq] at hs
    simp [fastRoll, hs] at h
  | Noun.cell (Noun.atom _) _, _, hs, _ => by simp [fastShape_cell, elemOk] at hs
  | Noun.cell (Noun.cell pax tem) rest, reg, hs, h => by
    simp only [fastShape_cell, elemOk, Bool.and_eq_true] at hs
    obtain ⟨⟨hl, hk⟩, hrest⟩ := hs
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    simp only [fastRoll, hl, if_true, hk, Option.bind_some] at h
    cases hr : registerTemplateN pax k (A 0) reg with
    | none => exact FailsAt.here hl hk hr hrest
    | some reg' =>
      rw [hr] at h
      exact FailsAt.there hl hk hr (fastRoll_failsAt rest reg' hrest h)

end FastM
end Compiler
end Formalization

#print axioms Formalization.Compiler.FastM.mold_fast_run
#print axioms Formalization.Compiler.FastM.vovum_fast_run
#print axioms Formalization.Compiler.FastM.pokeN_fast_shape
#print axioms Formalization.Compiler.FastM.fastRoll_shape
#print axioms Formalization.Compiler.FastM.fastRoll_failsAt
