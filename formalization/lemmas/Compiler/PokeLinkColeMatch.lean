import lemmas.Compiler.PokeLinkRegTem
import lemmas.Compiler.PokeLinkEvalBase
import lemmas.Compiler.CompFrom
import lemmas.Compiler.SkaPoke

/-!
# `+cole-match` answers `~` or `[~ ring]` (track P, README Gaps 23)

```hoon
++  cole-match
  |=  [b=bell seek=cape core=(jug path sock) arms=(jug ^ path) hot=(set ring)]
  ~+
  =/  cands=(set path)  (~(get ju arms) fol.b)
  ?:  =(~ cands)  ~
  |-                                    the path loop over `core`
  ?~  core  ~
  =;  matching-axe-any=(unit @)
    ?^  matching-axe-any  `[p.n.core u.matching-axe-any]
    =/  l  path-loop(core l.core)
    ?^  l  l
    path-loop(core r.core)
  ?.  (~(has in cands) p.n.core)  ~
  =/  templates=(set sock)  q.n.core
  |-                                    the template loop over `templates`
  ?~  templates  ~
  =;  matching-axe=(unit @)
    ?^  matching-axe  matching-axe
    =/  l  template-loop(templates l.templates)
    ?^  l  l
    template-loop(templates r.templates)
  ...                                   tests, then `axis=2` and
  |-                                    the formula loop
  ?.  &(?=(^ template-fol) (all:ca cape.template-fol))  ~
  ?:  =(data.template-fol fol.b)  `axis
  ?.  ?=([^ *] data.template-fol)  ~
  =/  h  fol-loop(template-fol (hed:so template-fol), axis (peg axis 2))
  ?^  h  h
  fol-loop(template-fol (tel:so template-fol), axis (peg axis 3))
```

The cut (`tools/gen/cmcut.py`) leaves every gate the loops call opaque except `hed:so`,
`tel:so` and `peg` in the formula loop: the shape of the answer does not depend on the
tests, since every branch answers `~`, a loop's answer, or `[~ axis]`.  A branch is followed
with `nock_op6_or` (either formula), not by running its test.

* `cmFl_ans`: the formula loop answers `~` or `[~ atom]` (`UnitAtom`), by induction on the
  data of `template-fol` (`hed:so` and `tel:so` answer its head or tail, or `~`:
  `so_hed_any`, `so_tel_any`), where the context gives them and `peg` (`FolCtx`, `folCtx_of`);
* `cmTl_ans`: so does the template loop, by recursion on `templates`;
* `cmPl_ans`: the path loop answers `~` or `[~ ring]` on a map with path keys (induction on
  `IsMap`);
* **`coleMatchP_ring`**: `+cole-match` answers a crash, `~` or `[~ ring]` on such a `core`,
  for any `hot`; `cmShape : CmShape`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel FinMap

-- BEGIN gen cmcut
/-- the arm `+cole-match`: its gate under `~%`, 557 cells. -/
def cmArm : Noun := armtab.«s8/cole-match».arm
/-- the battery of the gate, 534 cells: axis `109` of `cmArm`. -/
def cmBat : Noun := (slot? 109 cmArm).getD (A 0)
/-- `(~(get ju arms) fol.b)`, 21 cells: axis `30` of `cmBat`. -/
def cmGet : Noun := (slot? 30 cmBat).getD (A 0)
/-- the battery of the path loop, 493 cells: axis `2045` of `cmBat`. -/
def cmPlBat : Noun := (slot? 2045 cmBat).getD (A 0)
/-- `matching-axe-any`: the template loop where `(~(has in cands) p.n.core)`, 438 cells: axis `254` of `cmPlBat`. -/
def cmAny : Noun := (slot? 254 cmPlBat).getD (A 0)
/-- `(~(has in cands) p.n.core)`, 21 cells: axis `6` of `cmAny`. -/
def cmHasC : Noun := (slot? 6 cmAny).getD (A 0)
/-- the battery of the template loop, 404 cells: axis `477` of `cmAny`. -/
def cmTlBat : Noun := (slot? 477 cmAny).getD (A 0)
/-- `matching-axe`: the work on the template `n.templates`, 350 cells: axis `1019` of `cmTlBat`. -/
def cmBody : Noun := (slot? 1019 cmTlBat).getD (A 0)
/-- the test `?&(?=(^ template) !=(~ (yea:ca (int:ca seek cape.template))))`, 57 cells: axis `6` of `cmBody`. -/
def cmTmplTest : Noun := (slot? 6 cmBody).getD (A 0)
/-- `(huge:so less.b template)`, 19 cells: axis `62` of `cmBody`. -/
def cmNest : Noun := (slot? 62 cmBody).getD (A 0)
/-- `(jibe:so less.b template)`, 19 cells: axis `8158` of `cmBody`. -/
def cmJibe : Noun := (slot? 8158 cmBody).getD (A 0)
/-- `(hed:so template)`, 17 cells: axis `2042` of `cmBody`. -/
def cmHed : Noun := (slot? 2042 cmBody).getD (A 0)
/-- the battery of the formula loop, 156 cells: axis `261621` of `cmBody`. -/
def cmFlBat : Noun := (slot? 261621 cmBody).getD (A 0)
/-- `(~(has in hot) [p.n.core u.axe])`, 26 cells: axis `1046526` of `cmBody`. -/
def cmHot : Noun := (slot? 1046526 cmBody).getD (A 0)
/-- `(all:ca cape.template-fol)`, 17 cells: axis `986` of `cmFlBat`. -/
def cmAll : Noun := (slot? 986 cmFlBat).getD (A 0)
/-- `(hed:so template-fol)`, 17 cells: axis `515933` of `cmFlBat`. -/
def cmFHed : Noun := (slot? 515933 cmFlBat).getD (A 0)
/-- `(peg axis 2)`, 17 cells: axis `2063741` of `cmFlBat`. -/
def cmPeg2 : Noun := (slot? 2063741 cmFlBat).getD (A 0)
/-- `(tel:so template-fol)`, 17 cells: axis `4127709` of `cmFlBat`. -/
def cmFTel : Noun := (slot? 4127709 cmFlBat).getD (A 0)
/-- `(peg axis 3)`, 17 cells: axis `16510845` of `cmFlBat`. -/
def cmPeg3 : Noun := (slot? 16510845 cmFlBat).getD (A 0)

theorem cmArm_eq : cmArm = (C (A 7) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (C (A 0) (C (A 0) (A 0)))))) (C (C (A 1) cmBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x686374616d2d656c6f63) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1)))))) := by kernel_rfl
theorem cmBat_eq : cmBat = (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 8) (C cmGet (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) cmPlBat) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))) := by kernel_rfl
theorem cmGet_eq : cmGet = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0x7fff)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 57))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem cmPlBat_eq : cmPlBat = (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 246)))) (C (C (A 1) (A 0)) (C (A 8) (C cmAny (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 246) (C (A 0) (A 2010))) (C (A 0) (A 3)))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 246) (C (A 0) (A 4059))) (C (A 0) (A 7)))))) (C (A 0) (A 2))))))) (C (C (A 1) (A 0)) (C (C (A 0) (A 2008)) (C (A 0) (A 5)))))))))))))) := by kernel_rfl
theorem cmAny_eq : cmAny = (C (A 6) (C cmHasC (C (C (A 8) (C (C (A 0) (A 985)) (C (A 8) (C (C (A 1) cmTlBat) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (A 1) (A 0))))) := by kernel_rfl
theorem cmHasC_eq : cmHasC = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 2008))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem cmTlBat_eq : cmTlBat = (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 12)) cmBody)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 3)))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 123))) (C (A 0) (A 7)))))) (C (A 0) (A 2))))))) (C (A 0) (A 2)))))))))))) := by kernel_rfl
theorem cmBody_eq : cmBody = (C (A 6) (C cmTmplTest (C (C (A 1) (A 0)) (C (A 8) (C cmNest (C (A 6) (C (C (A 6) (C (C (A 0) (A 2)) (C (C (A 1) (A 0)) (C (A 6) (C cmJibe (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 8) (C cmHed (C (A 8) (C (C (A 1) (A 2)) (C (A 8) (C (C (A 8) (C (C (A 1) cmFlBat) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 30)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 0) (A 2)) (C (A 6) (C cmHot (C (C (A 0) (A 2)) (C (A 1) (A 0)))))))))))))) (C (A 1) (A 0)))))))))) := by kernel_rfl
theorem cmTmplTest_eq : cmTmplTest = (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 1023)))) (C (A 9) (C (A 86) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 1023)))) (C (A 9) (C (A 340) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2042)) (C (A 0) (A 12)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) := by kernel_rfl
theorem cmNest_eq : cmNest = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 1023)))) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2040)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem cmJibe_eq : cmJibe = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 2047)))) (C (A 9) (C (A 4) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4088)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem cmHed_eq : cmHed = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 2047)))) (C (A 9) (C (A 175) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem cmFlBat_eq : cmFlBat = (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 14))) (C (C (A 6) (C cmAll (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 29)) (C (A 0) (A 0x3ff9)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 6))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 29))) (C (C (A 3) (C (A 0) (A 58))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) cmFHed) (C (A 10) (C (C (A 6) cmPeg2) (C (A 0) (A 1)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) cmFTel) (C (A 10) (C (C (A 6) cmPeg3) (C (A 0) (A 3)))))))) (C (A 0) (A 2))))))) (C (A 1) (A 0)))))))) (C (A 1) (A 0))))))) := by kernel_rfl
theorem cmHot_eq : cmHot = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 0x1ffef))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 0x1ffd8)) (C (A 0) (A 5)))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem cmAll_eq : cmAll = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 0x3fff)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem cmFHed_eq : cmFHed = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 0x3fff)))) (C (A 9) (C (A 175) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem cmPeg2_eq : cmPeg2 = (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem cmFTel_eq : cmFTel = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 0x7fff)))) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 62))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem cmPeg3_eq : cmPeg3 = (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem ana_cmArm : slot? armtab.«s8/cole-match».cax ana = some cmArm := by kernel_rfl
-- END gen cmcut

/-- A branch answers what one of its two formulas answers. -/
theorem nock_op6_or {s b c d v : Noun} (h : nock s (C (A 6) (C b (C c d))) = some v) :
    nock s c = some v ∨ nock s d = some v := by
  simp only [nock_op6, Option.bind_eq_some_iff] at h
  obtain ⟨t, -, nx, hp, h⟩ := h
  rcases pick_eq_some hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl h
  · exact Or.inr h

/-- A push answers what its body answers on the pushed noun. -/
theorem nock_op8_some {s b c v : Noun} (h : nock s (C (A 8) (C b c)) = some v) :
    ∃ x, nock s b = some x ∧ nock (C x s) c = some v := by
  simp only [nock_op8, Option.bind_eq_some_iff] at h
  exact h

/-- A `(unit @)`: `~` or `[~ atom]`. -/
def UnitAtom (v : Noun) : Prop := v = A 0 ∨ ∃ m : Nat, v = C (A 0) (A m)

/-- `hed:so` on any cell `[c [dh dt]]` answers a sock whose data is `dh` or `~`. -/
theorem so_hed_any (ctx c dh dt : Noun) : ∃ c' d', nock (C so.hed.battery (C (C c (C dh dt)) ctx))
    so.hed.battery = some (C c' d') ∧ (d' = dh ∨ d' = A 0) := by
  unfold so.hed.battery
  rcases c with ⟨_ | _ | a⟩ | ⟨ch, ct⟩ <;> simp [nock_exec] <;>
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp⟩

/-- `tel:so` on any cell `[c [dh dt]]` answers a sock whose data is `dt` or `~`. -/
theorem so_tel_any (ctx c dh dt : Noun) : ∃ c' d', nock (C so.tel.battery (C (C c (C dh dt)) ctx))
    so.tel.battery = some (C c' d') ∧ (d' = dt ∨ d' = A 0) := by
  unfold so.tel.battery
  rcases c with ⟨_ | _ | a⟩ | ⟨ch, ct⟩ <;> simp [nock_exec] <;>
    exact ⟨_, _, ⟨rfl, rfl⟩, by simp⟩

/-- What the formula loop reads from the rest `K` of its subject `[bat axis template-fol K]`:
`hed:so` and `tel:so` (on the loop's core and on `[h core]`) answer the head or tail of the
data, or `~`; `peg` answers an axis. -/
def FolCtx (K : Noun) : Prop :=
  (∀ c dh dt ax, ∃ c' d', nock (C cmFlBat (C ax (C (C c (C dh dt)) K))) cmFHed = some (C c' d') ∧
    (d' = dh ∨ d' = A 0)) ∧
  (∀ c dh dt ax hh, ∃ c' d', nock (C hh (C cmFlBat (C ax (C (C c (C dh dt)) K)))) cmFTel = some (C c' d') ∧
    (d' = dt ∨ d' = A 0)) ∧
  (∀ n, 1 ≤ n → ∀ tf, nock (C cmFlBat (C (A n) (C tf K))) cmPeg2 = some (A (pegF n 2))) ∧
  (∀ n, 1 ≤ n → ∀ tf hh, nock (C hh (C cmFlBat (C (A n) (C tf K)))) cmPeg3 = some (A (pegF n 3)))

set_option maxHeartbeats 2000000 in
/-- The context of the formula loop inside `+cole-match` (`ana` under the pushes). -/
theorem folCtx_of (nest tmp Tb tps Pb cands Q sam : Noun) :
    FolCtx (C nest (C tmp (C Tb (C tps (C Pb (C cands (C Q (C sam ana)))))))) := by
  refine ⟨fun c dh dt ax => ?_, fun c dh dt ax hh => ?_, fun n hn tf => ?_, fun n hn tf hh => ?_⟩
  · obtain ⟨c', d', e, hd⟩ := so_hed_any (C so.battery lib) c dh dt
    refine ⟨c', d', ?_, hd⟩
    rw [cmFHed_eq]
    simp [nock_exec, so.lib.arm_at, so_lib_arm, so.hed.arm_at, so_hed_arm, e]
  · obtain ⟨c', d', e, hd⟩ := so_tel_any (C so.battery lib) c dh dt
    refine ⟨c', d', ?_, hd⟩
    rw [cmFTel_eq]
    simp [nock_exec, so.lib.arm_at, so_lib_arm, so.tel.arm_at, so_tel_arm, e]
  · rw [cmPeg2_eq]
    simp [nock_exec, ana_l1, peg.arm_at, peg_arm, peg_gate layer1 cf_arith n hn 2 (by omega)]
  · rw [cmPeg3_eq]
    simp [nock_exec, ana_l1, peg.arm_at, peg_arm, peg_gate layer1 cf_arith n hn 3 (by omega)]

set_option maxHeartbeats 2000000 in
/-- The formula loop where the data of `template-fol` is an atom: no recursion. -/
theorem cmFl_atom {K c : Noun} {a n : Nat} {v : Noun}
    (h : nock (C cmFlBat (C (A n) (C (C c (A a)) K))) cmFlBat = some v) : UnitAtom v := by
  conv at h => lhs; arg 2; rw [cmFlBat_eq]
  simp only [nock_op7, nock_op0, slot?_one, Option.bind_some] at h
  rcases nock_op6_or h with h | h
  · rcases nock_op6_or h with h | h
    · simp [nock_exec] at h
      exact Or.inr ⟨n, h.symm⟩
    · simp [nock_exec] at h
      exact Or.inl h.symm
  · simp [nock_exec] at h
    exact Or.inl h.symm

set_option maxHeartbeats 4000000 in
/-- **The formula loop answers `~` or `[~ atom]`** where the data of `template-fol` is `d`
(induction on `d`). -/
theorem cmFl_cell {K : Noun} (hK : FolCtx K) (d : Noun) : ∀ (c : Noun) (n : Nat) (v : Noun), 1 ≤ n →
    nock (C cmFlBat (C (A n) (C (C c d) K))) cmFlBat = some v → UnitAtom v := by
  induction d with
  | atom a => intro c n v _ h; exact cmFl_atom h
  | cell dh dt ihh iht =>
    intro c n v hn h
    have hn2 := pegF_pos n hn 2 (by omega)
    have hn3 := pegF_pos n hn 3 (by omega)
    conv at h => lhs; arg 2; rw [cmFlBat_eq]
    simp only [nock_op7, nock_op0, slot?_one, Option.bind_some] at h
    rcases nock_op6_or h with h | h
    · rcases nock_op6_or h with h | h
      · simp [nock_exec] at h
        exact Or.inr ⟨n, h.symm⟩
      · rcases nock_op6_or h with h | h
        · obtain ⟨h1, e1, h⟩ := nock_op8_some h
          obtain ⟨c1, d1, eH, hd1⟩ := hK.1 c dh dt (A n)
          simp [nock_exec, eH, hK.2.2.1 n hn] at e1
          have i1 : UnitAtom h1 := by
            rcases hd1 with rfl | rfl
            · exact ihh c1 _ h1 hn2 e1
            · exact cmFl_atom e1
          rcases nock_op6_or h with h | h
          · obtain ⟨c2, d2, eT, hd2⟩ := hK.2.1 c dh dt (A n) h1
            simp [nock_exec, eT, hK.2.2.2 n hn] at h
            rcases hd2 with e | e <;> rw [e] at h
            · exact iht c2 _ v hn3 h
            · exact cmFl_atom h
          · simp [nock_exec] at h
            exact h ▸ i1
        · simp [nock_exec] at h
          exact Or.inl h.symm
    · simp [nock_exec] at h
      exact Or.inl h.symm

set_option maxHeartbeats 2000000 in
/-- **The formula loop answers `~` or `[~ atom]`** (it answers `~` where `template-fol` is an
atom). -/
theorem cmFl_ans {K : Noun} (hK : FolCtx K) (tf : Noun) (n : Nat) (v : Noun) (hn : 1 ≤ n)
    (h : nock (C cmFlBat (C (A n) (C tf K))) cmFlBat = some v) : UnitAtom v := by
  rcases tf with a | ⟨c, d⟩
  · conv at h => lhs; arg 2; rw [cmFlBat_eq]
    simp [nock_exec] at h
    exact Or.inl h.symm
  · exact cmFl_cell hK d c n v hn h

set_option maxHeartbeats 2000000 in
/-- The work on one template answers `~` or `[~ atom]`: `~`, or the formula loop's answer. -/
theorem cmBody_ans {P : Noun} (hP : ∀ nest tmp tps, FolCtx (C nest (C tmp (C cmTlBat (C tps P)))))
    {nd tps v : Noun} (h : nock (C nd (C cmTlBat (C tps P))) cmBody = some v) : UnitAtom v := by
  rw [cmBody_eq] at h
  rcases nock_op6_or h with h | h
  · simp [nock_exec] at h
    exact Or.inl h.symm
  obtain ⟨ns, -, h⟩ := nock_op8_some h
  rcases nock_op6_or h with h | h
  · obtain ⟨tf, -, h⟩ := nock_op8_some h
    obtain ⟨two, e2, h⟩ := nock_op8_some h
    simp only [nock_op1, Option.some.injEq] at e2
    subst e2
    obtain ⟨axe, hax, h⟩ := nock_op8_some h
    simp [nock_exec] at hax
    have ia := cmFl_ans (hP ns nd tps) tf 2 axe (by omega) hax
    rcases nock_op6_or h with h | h
    · simp [nock_exec] at h
      exact h ▸ ia
    · rcases nock_op6_or h with h | h
      · simp [nock_exec] at h
        exact h ▸ ia
      · simp [nock_exec] at h
        exact Or.inl h.symm
  · simp [nock_exec] at h
    exact Or.inl h.symm

set_option maxHeartbeats 2000000 in
/-- **The template loop answers `~` or `[~ atom]`** (recursion on `templates`). -/
theorem cmTl_ans {P : Noun} (hP : ∀ nest tmp tps, FolCtx (C nest (C tmp (C cmTlBat (C tps P))))) :
    ∀ (tps v : Noun), nock (C cmTlBat (C tps P)) cmTlBat = some v → UnitAtom v
  | Noun.atom a, v, h => by
    conv at h => lhs; arg 2; rw [cmTlBat_eq]
    simp only [nock_op7, nock_op0, slot?_one, Option.bind_some] at h
    rcases nock_op6_or h with h | h
    · simp [nock_exec] at h
      exact Or.inl h.symm
    · obtain ⟨ma, hma, -⟩ := nock_op8_some h
      simp [nock_exec] at hma
  | Noun.cell nd t, v, h => by
    conv at h => lhs; arg 2; rw [cmTlBat_eq]
    simp only [nock_op7, nock_op0, slot?_one, Option.bind_some] at h
    rcases nock_op6_or h with h | h
    · simp [nock_exec] at h
      exact Or.inl h.symm
    obtain ⟨ma, hma, h⟩ := nock_op8_some h
    obtain ⟨nd', hnd, hma⟩ := nock_op8_some hma
    have im := cmBody_ans hP hma
    rcases nock_op6_or h with h | h
    · obtain ⟨lr, hl, h⟩ := nock_op8_some h
      cases t with
      | atom b => simp [nock_exec] at hl
      | cell l r =>
        simp [nock_exec] at hl
        have il := cmTl_ans hP l lr hl
        rcases nock_op6_or h with h | h
        · simp [nock_exec] at h
          exact cmTl_ans hP r v h
        · simp [nock_exec] at h
          exact h ▸ il
    · simp [nock_exec] at h
      exact h ▸ im

/-- A path is a list of atoms. -/
theorem pathN_list : ∀ {p : Noun}, PathN p → ∃ l : List Nat, p = listNoun A l
  | Noun.atom a, h => by
    simp only [PathN, ListOf] at h
    subst h
    exact ⟨[], rfl⟩
  | Noun.cell (Noun.atom a) t, h => by
    simp only [PathN, ListOf] at h
    obtain ⟨l, rfl⟩ := pathN_list (p := t) h.2
    exact ⟨a :: l, rfl⟩
  | Noun.cell (Noun.cell _ _) _, h => by
    simp only [PathN, ListOf, AtomN] at h
    exact h.1.elim

set_option maxHeartbeats 4000000 in
/-- **The path loop answers `~` or `[~ ring]`** on a map whose keys are paths (induction on
the map). -/
theorem cmPl_ans (cands Q x sek ar hot : Noun) {co : Noun} (hm : IsMap mugF co) (hk : PathKeys co) :
    ∀ v, nock (C cmPlBat (C cands (C Q (C (C x (C sek (C co (C ar hot)))) ana)))) cmPlBat = some v →
      v = A 0 ∨ ∃ n : Ring, v = C (A 0) n.toNoun := by
  induction hm with
  | nil =>
    intro v h
    conv at h => lhs; arg 2; rw [cmPlBat_eq]
    simp [nock_exec] at h
    exact Or.inl h.symm
  | @node p q l r _ _ _ _ ihl ihr =>
    intro v h
    have hkl : PathKeys l := fun k w hg => hk k w (Get.left hg)
    have hkr : PathKeys r := fun k w hg => hk k w (Get.right hg)
    conv at h => lhs; arg 2; rw [cmPlBat_eq]
    simp only [nock_op7, nock_op0, slot?_one, Option.bind_some] at h
    rcases nock_op6_or h with h | h
    · simp [nock_exec] at h
      exact Or.inl h.symm
    obtain ⟨mx, hmx, h⟩ := nock_op8_some h
    have im : UnitAtom mx := by
      rw [cmAny_eq] at hmx
      rcases nock_op6_or hmx with hmx | hmx
      · simp [nock_exec] at hmx
        exact cmTl_ans (fun nest tmp tps => folCtx_of nest tmp cmTlBat tps cmPlBat cands Q _) _ _ hmx
      · simp [nock_exec] at hmx
        exact Or.inl hmx.symm
    rcases nock_op6_or h with h | h
    · obtain ⟨lr, hl, h⟩ := nock_op8_some h
      simp [nock_exec] at hl
      have il := ihl hkl lr hl
      rcases nock_op6_or h with h | h
      · simp [nock_exec] at h
        exact ihr hkr v h
      · simp [nock_exec] at h
        exact h ▸ il
    · rcases im with rfl | ⟨m, rfl⟩
      · simp [nock_exec] at h
      · simp [nock_exec] at h
        obtain ⟨pl, rfl⟩ := pathN_list (hk p q Get.here)
        exact Or.inr ⟨⟨pl, m⟩, by rw [← h]; rfl⟩

set_option maxHeartbeats 2000000 in
/-- **`+cole-match` answers a crash, `~` or `[~ ring]`** on a `core` that is a map with path
keys, for any `hot`. -/
theorem coleMatchP_ring (x sek co ar hot : Noun) (hm : IsMap mugF co) (hk : PathKeys co) :
    CmRing (coleMatchP x sek co ar hot) := by
  cases e : coleMatchP x sek co ar hot with
  | none => exact Or.inl rfl
  | some v =>
    right
    unfold coleMatchP coleMatchCall at e
    simp [nock_exec, ana_cmArm, cmArm_eq] at e
    rw [cmBat_eq] at e
    simp only [nock_op11_cell, nock_op1, Option.bind_some] at e
    obtain ⟨cands, -, e⟩ := nock_op8_some e
    rcases nock_op6_or e with e | e
    · simp [nock_exec] at e
      exact Or.inl (by rw [e])
    · simp [nock_exec] at e
      rcases cmPl_ans cands _ x sek ar hot hm hk v e with rfl | ⟨n, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, rfl⟩

/-- **`CmShape`**: proved. -/
theorem cmShape : CmShape := fun x sek co ar hs hk => coleMatchP_ring x sek co ar (A 0) hs.1 hk

end Compiler
end Formalization
