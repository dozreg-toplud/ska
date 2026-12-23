import lemmas.Compiler.CompTarjanLink

/-!
# `+scc-of`: the constants of the gate and its battery on the current pill (helper SCO)

The part of `lemmas/Compiler/PokeLinkSccHit.lean` that is about the pill alone (the constants `sccCore`,
`sccArmN` (`sccArm` there: `SkaModel.Total.sccArm` exists), `sccBunt`, `sccBat`, `sccMiss`, `sccGetF`, `sccTestF`, `sccHitF`, `sccHint`, their `kernel_rfl`
facts, `sccG_eq`, `sccBat_run`), moved here on 2026-12-23: that file imports `lemmas/Compiler/PokeLinkScc.lean`,
whose chain (`PokeLinkFull` and below it `lemmas/Ska/CompModel.lean`) no longer builds.  The theorems are word
for word; the kernel facts are checked against the current pill by the build.  Not moved: `sccG_hit`,
`SccImageMiss`, `sccImage_of_miss` (they need the old poke model).  The three one-line definitions this file
used from that chain are copied under names of their own: `scoLib` (`corLib`, the library of the compiler's
core `Pill.cor`), `scoGateAt` (`gateAt`) and `scoSlamG` (`slamG`), and `sccG` (`PokeLinkScc.lean` 43).
Namespace `Formalization.Link`, so that this file and the old one never clash.

What moved: the arm of `+scc-of` in `sccCore` is now `6111` (it was `96127`); the battery is at axis `109` of the
arm as before, and it is the formula `fol1` of the row `s6/scc-of/$` (axis `391149` of `sccCore`).  The other
axes (`7` of the library, `109`, `62`, `65535`) and the `%fast` hint are unchanged.

The arm `6111` of the core `sccCore` (axis `7` of the library) is
`[7 [8 [1 bunt] [1 bat] 0 1] [11 [%fast [1 clue]] [0 1]]]`, and its battery `sccBat` (409 cells) is
`[8 get [6 ?=(@ s) miss hit]]`.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel Compiler

/-- The library of the compiler's core (`corLib` of `lemmas/Ska/PokeEnc.lean` 249). -/
def scoLib : Noun := match cor with | Noun.cell _ (Noun.cell _ (Noun.cell _ t)) => t | _ => A 0

/-- The arm `k` of the core `c`, run on `c` (`gateAt` of `PokeLinkFull.lean`). -/
def scoGateAt (c : Noun) (k : Nat) : Option Noun := (slot? k c).bind fun a => nock c a

/-- A gate slammed on a sample (`slamG` of `PokeLinkFull.lean`). -/
def scoSlamG (g sam : Noun) : Option Noun :=
  (edit? 6 sam g).bind fun g' => (slot? 2 g').bind fun f => nock g' f

/-- The core of `+scc-of` (`..ride`): axis `7` of the library. -/
def sccCore : Noun := (slot? 7 scoLib).getD (A 0)
/-- The arm `6111` of `sccCore`. -/
def sccArmN : Noun := (slot? 6111 sccCore).getD (A 0)
def sccBunt : Noun := (slot? 53 sccArmN).getD (A 0)
/-- The battery of the gate (409 cells). -/
def sccBat : Noun := (slot? 109 sccArmN).getD (A 0)
/-- The cache miss (373 cells). -/
def sccMiss : Noun := (slot? 62 sccBat).getD (A 0)

/-- `s=(~(get by sccs) b)`. -/
def sccGetF : Noun :=
  C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143))))
    (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))
    (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))
/-- `?=(@ s)`. -/
def sccTestF : Noun := C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))
/-- `[u.s sccs]`. -/
def sccHitF : Noun := C (C (A 0) (A 5)) (C (A 0) (A 59))
/-- The `%fast` hint of `~%  %scc-of  ..ride  ~`. -/
def sccHint : Noun := C (A 1953718630) (C (A 1) (C (A 112627688891251) (C (C (A 0) (A 32767)) (A 0))))

/-- The gate of `+scc-of` (arm `6111` of axis `7` of the library) slammed on `[func calls sccs]`. -/
def sccG (func ca sc : Noun) : Option Noun :=
  (slot? 7 scoLib).bind fun c => (scoGateAt c 6111).bind fun g => scoSlamG g (C func (C ca sc))

theorem corLib_sccCore : slot? 7 scoLib = some sccCore := by kernel_rfl
theorem sccCore_arm : slot? 6111 sccCore = some (C (A 7) (C (C (A 8) (C (C (A 1) sccBunt)
    (C (C (A 1) sccBat) (C (A 0) (A 1))))) (C (A 11) (C sccHint (C (A 0) (A 1)))))) := by kernel_rfl
theorem sccBat_eq : sccBat = C (A 8) (C sccGetF (C (A 6) (C sccTestF (C sccMiss sccHitF)))) := by kernel_rfl
theorem sccCore_hoon : slot? 65535 sccCore = some layer2 := by kernel_rfl

/-- **The gate of `+scc-of` on its sample.** -/
theorem sccG_eq (func ca sc : Noun) :
    sccG func ca sc = nock (C sccBat (C (C func (C ca sc)) sccCore)) sccBat := by
  simp [sccG, corLib_sccCore, scoGateAt, sccCore_arm, scoSlamG, sccHint, nock_exec]

/-- The battery on a sample, with the hit branch open. -/
theorem sccBat_run (sub : Noun) :
    nock sub sccBat = (nock sub sccGetF).bind fun s =>
      (nock (C s sub) sccTestF).bind fun t =>
        if t = A 0 then nock (C s sub) sccMiss else if t = A 1 then nock (C s sub) sccHitF else none := by
  conv => lhs; rw [sccBat_eq]
  simp only [nock_exec]
  cases nock sub sccGetF with
  | none => rfl
  | some s =>
    simp only [Option.bind_some]
    cases nock (C s sub) sccTestF with
    | none => rfl
    | some t =>
      simp only [Option.bind_some]
      rcases t with (_ | _ | t) | ⟨_, _⟩ <;> simp [nock_exec, Nock.pick]

end Link
end Formalization
