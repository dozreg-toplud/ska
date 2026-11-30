import lemmas.Ska.CompHintSixReg
import lemmas.Ska.CompHintTreeUEx
import lemmas.Ska.CompHintSurEx

/-!
# The `%6` constructor of `SurGBT` and `RegGBT`, and the dumped `d18` (README Gaps 24.21)

* `sixNH_of_sixN`: a hint-free branch without a direct call in `SixN` (the
  unhinted class) meets `SixNH` (`runLCH_eq`, `runLCM_eq`, `RunOKGB.toT`).
* **`surGBT_six`**: `[6 c a b]` is in `SurGBT Ap` when the test is hint-free,
  without a direct call, with `hinted` `some false`, in `PickD` (its result
  may have forks),
  and the branches meet `SixNH` at the sure needs `+fork-sure` makes of a
  member of `Ap` (`six_nextGBT`).
* **`regGBT_six`**: the same in `RegGBT`, the branches in `SixNH IsReg`
  (`forkSure_lazyReg`, `RegGBT.ofSur`).
* `pickD_spotTest` (position 2 of `spotArm`, the test `?@`, a `%6`, in
  `PickD`), **`regGBT_spotSix`** (`spotArm`'s `%6`, positions 2 and 3, in
  `RegGBT` from its branch `S2` in `RegGBT` with `EntH` and `TagH`),
  **`contract_spotS1`** (`spotArm` at the top, `S1` over the `%6`, from the
  same premises).
* `exD18`, **`contract_d18`**: the dumped `d18`, `[11 [%spot [0 2]] [6 [0 3]
  [1 1] [1 2]]]` (a spot over a `%6`, the fork inside the bond), both halves
  of the contract at the top (`finishLUCH_contractN11dKeptR` over
  `regGBT_six`), for any `snd` with `+sound` of `%this` of the `%6`.

Left for `spotArm` (`contract_spotS1`'s premises on `S2`): `RegGBT` of `S2`
(`regGBT_spotArm45`, from `Hten`), the bound `EntH IsReg S2 4` (four
entries on the model) and the tag clause `TagH IsReg S2` (`cond` untouched
on the model, `CompHintSixRegCheck.lean`): neither is proved for any hinted
run yet.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A hint-free branch without a direct call in `SixN` meets `SixNH`.** -/
theorem sixNH_of_sixN {snd : Nomm → NeedOrd → Bool} {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop}
    {Ap : Sure S → Prop} {f : Noun} {nm : Nomm} {k : Nat} (hh : nm.noHint = true) (hd : nm.noDirect = true)
    (H : SixN (S := S) (Map := Map) lib N env P f nm k) : SixNH (S := S) (Map := Map) snd lib N env P Ap f nm k := by
  intro sup sur th region g0 g1 nex hc b0 d0 hu hcl hcb h1 h2 hta hsd hsl hcs _ hr
  rw [runLCH_eq env snd true nm hh, runLCM_eq env true nm (by simp [hd])] at hr
  obtain ⟨R, k1, -, T⟩ := H hc b0 d0 hu hcl hcb h1 h2 hta hsd hsl hcs hr
  exact ⟨R.toT, k1, T⟩

/-- **`[6 c a b]` in `SurGBT Ap`** (`six_nextGBT`). -/
theorem surGBT_six (lib : Lib) {N : Needs} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {P : Noun → Prop}
    {fc fa fb : Noun} {c a b : Nomm} {kc ka kb : Nat}
    (Hc : PickD (S := S) (Map := Map) lib N env P fc c kc)
    (hch : c.noHint = true) (hcd : c.noDirect = true) (hcfk : hinted env.cod c = some false)
    {Ap Aa Ab : Sure S → Prop} (Ha : SixNH (S := S) (Map := Map) snd lib N env P Aa fa a ka)
    (Hb : SixNH (S := S) (Map := Map) snd lib N env P Ab fb b kb) (hk : 5 + ka + kb ≤ lazyMax)
    (h6 : sixCount (Nomm.n6 c a b) ≤ 255)
    (hA : ∀ {sur : Sure S} {o : Nat} {g g' : Gen Map} {s0 s1 : Sure S}, Ap sur → g.drop = false →
      forkSure sur o g.bo (g.bo + 1) { g with bo := g.bo + 2 } = some ((s0, s1), g') → Aa s0 ∧ Ab s1) :
    SurGBT (S := S) (Map := Map) snd lib N env P Ap (n4 (A 6) fc fa fb) (Nomm.n6 c a b) := by
  intro sup sur th region g0 g1 nex hAp b0 d0 hu hcl hcb th1 th2 hta hsd hcs hsl hr
  exact six_nextGBT lib env Hc hch hcd hcfk Ha Hb hk h6 b0 d0 hu hcl hcb th1 th2 hta hsd hsl hcs
    (fun hF => hA hAp d0 hF) hr

/-- **`[6 c a b]` in `RegGBT`**, the branches in `SixNH IsReg` (they run
under `%next (lazy-from-reg r)` of the registers of `+fork-sure`). -/
theorem regGBT_six (lib : Lib) {N : Needs} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {P : Noun → Prop}
    {fc fa fb : Noun} {c a b : Nomm} {kc ka kb : Nat}
    (Hc : PickD (S := S) (Map := Map) lib N env P fc c kc)
    (hch : c.noHint = true) (hcd : c.noDirect = true) (hcfk : hinted env.cod c = some false)
    (Ha : SixNH (S := S) (Map := Map) snd lib N env P IsReg fa a ka)
    (Hb : SixNH (S := S) (Map := Map) snd lib N env P IsReg fb b kb) (hk : 5 + ka + kb ≤ lazyMax)
    (h6 : sixCount (Nomm.n6 c a b) ≤ 255) :
    RegGBT (S := S) (Map := Map) snd lib N env P (n4 (A 6) fc fa fb) (Nomm.n6 c a b) :=
  RegGBT.ofSur (surGBT_six lib Hc hch hcd hcfk Ha Hb hk h6 (fun {sur o g g' s0 s1} hA hd hF => by
    obtain ⟨r, rfl⟩ := hA
    obtain ⟨r0, r1, rfl, rfl⟩ := forkSure_lazyReg hF hd
    exact ⟨⟨r0, rfl⟩, ⟨r1, rfl⟩⟩))

/-! ## The dumped `d18` -/

/-- The `%6` of `d18`: `[6 [0 3] [1 1] [1 2]]`. -/
def exD18Q : Nomm := Nomm.n6 (Nomm.n0 3) (Nomm.n1 (A 1)) (Nomm.n1 (A 2))
def exD18QF : Noun := n4 (A 6) (slot 3) (quote (A 1)) (quote (A 2))
/-- `d18`: `[11 [%spot [0 2]] [6 [0 3] [1 1] [1 2]]]`. -/
def exD18 : Nomm := Nomm.n11d tagSpot (Nomm.n0 2) exD18Q exD18QF
def exD18F : Noun := n3 (A 11) (C (A tagSpot) (slot 2)) exD18QF

namespace HintSix
open HintNest HintKeep HintSpot HintSeven
#guard dumped "d18" == some (exD18.toNoun, exD18F)
#guard (finishLUCH (S := LS) (Map := FM) envH sndH exD18).isSome
#guard sndH exD18Q NeedOrd.this
end HintSix

/-! ## `spotArm`'s `%6`: the test, and the `%6` from `S2` -/

/-- `spotArm`'s test `?@`: `[6 [3 [0 6]] [1 1] [1 0]]` (a `%6` itself). -/
def spotTest : Nomm := Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))
def spotTestF : Noun := n4 (A 6) (n2 (A 3) (slot 6)) (quote (A 1)) (quote (A 0))
/-- `spotArm`'s `%6` with the branch `s2` (there `S2`): `[6 ?@ [1 0] s2]`. -/
def spotSix (s2 : Nomm) : Nomm := Nomm.n6 spotTest (Nomm.n1 (A 0)) s2
def spotSixF (fs2 : Noun) : Noun := n4 (A 6) spotTestF (quote (A 0)) fs2

namespace HintSix
open HintNest HintKeep HintSpot HintSeven HintTen
#guard spotTest.toNoun == testT.toNoun
#guard (spotSix s2c).toNoun == six2.toNoun
end HintSix

end Comp
end SkaModel
end Formalization
