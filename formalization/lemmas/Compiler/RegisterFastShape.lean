import lemmas.Compiler.RegisterFast
import lemmas.Compiler.SkaPoke
import lemmas.Compiler.FrameCall

/-!
# Every return of `+register-fast` is `[miss regs]` with a flag `miss`

The gate's battery has 18230 distinct cells (2 million as a tree, because
the traps of its prints quote types), so it is not run symbolically.  The
abstract interpreter of `FrameCall.lean` is run on it by the kernel instead,
from the base `S = [battery [[clue prod reg] ana]]` (shape `sub []`), with:

1. the resolver `rfK`, which knows the battery (paths under `[false]`) and
   `ana` (paths under `[true, true]`), so that a formula pulled from `ana` is
   a known noun;
2. three followed formulas (`rfFol`): the battery of `print-ska`
   (`[9 97710 0 255]`, axis `254` of `ana`), the arm `same` of layer 2 that it
   pulls (`[8 [1 0] [1 0 6] 0 1]`), and the battery `[0 6]` of the gate that
   `same` builds.  So `%-  (print-ska n |.(...))  gen` returns the shape of
   `gen`, and the trap of the print is never run;
3. two summaries, one for each loop, `past-loop` (`rfL1`, the battery at
   axis `1123630016355293` of the gate's battery) and `sock-loop` (`rfL2`, at
   axis `4602388546991284221`): on a core of the shape that the gate builds
   for the loop (`rfPre1`, `rfPre2`, with `gen` as `[%.n reg]`, that is
   `[1 reg]`, at its axis), every run returns `[0 reg]`, `[1 reg]`, or
   `[0 x]`, `[1 x]` with `x` a return of `+register-template` (`pr 0`);
4. one ASSUMED summary (`rfRtSumm`, F6 2026-11-30): a call of the battery of
   `+register-template` (`rfRtBat`; the run follows the arm `rfRtArm` that
   builds the gate) on the sample `[[* *] * * reg]` with `reg` the base's
   registrations returns `pr 0`, a noun with the property `P 0` of the
   caller's choice; the caller proves it (`SummHolds`).

The kernel checks the two loop summaries (`rf_summ_ok`) and the run of the
gate (`rf_main_ok`), and `absNockS_sound` turns them into `registerFast_out`:
every return of the gate is `[miss reg]` or `[miss x]` with `P 0 x`, for
every `P` whose `0` holds of the returns of `+register-template` there.  At
`P := True` it is `registerFastShape`; at `P 0 := RegsGood` it gives
`regFast_keeps` (`RegisterFastOK.lean`).  With it `RegisterFastIs` holds for
every `Env Noun` whose `registerFast` is the pill's decoded run
(`registerFastIs_pill`), and the analysis part of `+ska-poke` is linked with
no hypothesis on `+register-fast` (`ska_poke_ana_iff_pill`).
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana Frame FrameCall

/-- The nouns of the base that the run may read as formulas: the battery and
`ana`. -/
def rfK : List Bool → Option Noun
  | false :: rest => slotAtPath register_fast.battery rest
  | true :: true :: rest => slotAtPath ana rest
  | _ => none

/-- The arm `same` of layer 2, `|*(* +<)`. -/
def rfSameF : Noun := C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 0) (A 6))) (C (A 0) (A 1))))

/-- The battery of the gate `print-ska`. -/
def rfPsBat : Noun := C (A 9) (C (A 97710) (C (A 0) (A 255)))

/-- The battery of a gate formula `[8 [1 sam] [1 bat] 0 1]` (how `|=` compiles). -/
def gateBat : Noun → Noun
  | .cell (.atom 8) (.cell _ (.cell (.cell (.atom 1) b) _)) => b
  | _ => .atom 0

/-- The arm `+register-template` of `ana` (it builds the gate), and the
battery of that gate. -/
def rfRtArm : Noun := armtab.«s8/register-template».arm
def rfRtBat : Noun := gateBat rfRtArm

/-- The formulas whose calls the run follows. -/
def rfFol (g : Noun) : Bool := g == C (A 0) (A 6) || g == rfSameF || g == rfPsBat || g == rfRtArm

/-- The batteries of `past-loop` and `sock-loop`. -/
def rfL1 : Noun := (slot? 1123630016355293 register_fast.battery).getD (A 0)
def rfL2 : Noun := (slot? 4602388546991284221 register_fast.battery).getD (A 0)

/-- `gen` as the gate builds it, `[%.n reg]`. -/
def rfGen : Ab := .cell (.lit (A 1)) (.sub [true, false, true, true])

/-- The core of `past-loop`: its battery, `past`, `fore`, `batt`, `axis`, the
parent, `label`, the clue (all unknown), `prod`, `gen`, and the gate. -/
def rfPre1 : Ab :=
  let u : Ab := .unk
  .cell (.lit rfL1) (.cell u (.cell u (.cell u (.cell u (.cell u (.cell u
    (.cell (.sub [true, false, false, true]) (.cell rfGen (.sub [])))))))))

/-- The core of `sock-loop`: its battery, `socks`, `pax`, over the core of
`past-loop`. -/
def rfPre2 : Ab := .cell (.lit rfL2) (.cell .unk (.cell (.cell .unk .unk) rfPre1))

/-- The path of `reg` in the base `[battery [[clue prod reg] ana]]`. -/
def rfReg : List Bool := [true, false, true, true]

/-- What every run of the gate and of the two loops returns: `[miss reg]`, or
`[miss x]` with `x` a return of `+register-template` (`pr 0`). -/
def rfPost : List Ab :=
  [.cell (.lit (A 0)) (.sub rfReg), .cell (.lit (A 1)) (.sub rfReg),
    .cell (.lit (A 0)) (.pr 0), .cell (.lit (A 1)) (.pr 0)]

/-- The core of a call of `+register-template`: its battery, the sample
`[pax tem clue reg]` with a cell `pax` and the base's `reg`, and `ana`. -/
def rfRtPre : Ab :=
  .cell (.lit rfRtBat) (.cell (.cell (.cell .unk .unk) (.cell .unk (.cell .unk (.sub rfReg)))) (.sub [true, true]))

/-- **The assumed entry**: such a call returns a noun with `P 0`. -/
def rfRtSumm : Summ := ⟨rfRtPre, .lit rfRtBat, [.pr 0]⟩

/-- The checked entries, one for each loop. -/
def rfLoops : List Summ := [⟨rfPre1, .lit rfL1, rfPost⟩, ⟨rfPre2, .lit rfL2, rfPost⟩]

def rfSm : List Summ := rfLoops ++ [rfRtSumm]

def rfOK (r : Ab) : Bool := rfPost.any fun p => le r p

theorem rf_summ_ok : rfLoops.all (summOK rfK rfFol rfSm 1000) = true := by kernel_rfl

theorem rf_main_ok :
    (absNockS rfK rfFol rfSm 1000 (.sub []) register_fast.battery).all rfOK = true := by
  kernel_rfl

/-- The summaries hold where the assumed one does. -/
theorem rf_summs {P : Nat → Noun → Prop} {S : Noun} (hrt : SummHolds P S rfRtSumm) :
    SummsOK P S rfK rfFol rfSm 1000 := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact Or.inl (List.all_eq_true.1 rf_summ_ok e h)
  · rw [List.mem_singleton.1 h]; exact Or.inr hrt

theorem rfK_ok (s : Noun) : KOK (C register_fast.battery (C s ana)) rfK := by
  intro q n hq
  match q, hq with
  | false :: rest, hq => simpa [rfK, slotAtPath] using hq
  | true :: true :: rest, hq => simpa [rfK, slotAtPath] using hq

/-- **Every return of the pill's `+register-fast` is `[miss reg]` or
`[miss x]` with `P 0 x`**, where every return of `+register-template` on
`reg` at a cell path has `P 0` (`hrt`). -/
theorem registerFast_out {P : Nat → Noun → Prop} {h f : Sock} {r x : Noun}
    (hrt : SummHolds P (C register_fast.battery (C (C h.toNoun (C f.toNoun r)) ana)) rfRtSumm)
    (hx : regFastRun h f r = some x) :
    ∃ b : Bool, x = C (flag b) r ∨ ∃ y, x = C (flag b) y ∧ P 0 y := by
  have he := nock_eq_some_iff.1 hx
  obtain ⟨s, hs, gs⟩ := absNockS_sound (rfK_ok (C h.toNoun (C f.toNoun r))) (rf_summs hrt) he 1000 (.sub [])
    (by simp [Ab.Gam, slotAtPath])
  have hok := List.all_eq_true.1 rf_main_ok s hs
  obtain ⟨p, hp, lp⟩ := List.any_eq_true.1 hok
  have gp := le_sound lp gs
  simp only [rfPost, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> obtain ⟨a, y, rfl, ga, gy⟩ := gp <;>
    simp only [Ab.Gam, rfReg, slotAtPath, Option.some.injEq] at ga gy <;> subst ga
  · exact ⟨true, Or.inl (by subst gy; rfl)⟩
  · exact ⟨false, Or.inl (by subst gy; rfl)⟩
  · exact ⟨true, Or.inr ⟨y, rfl, gy⟩⟩
  · exact ⟨false, Or.inr ⟨y, rfl, gy⟩⟩

/-- **`RegisterFastShape`**: every return of the pill's `+register-fast` is
`[miss regs]` with a flag `miss` (`registerFast_out` at `P := True`). -/
theorem registerFastShape : RegisterFastShape := by
  intro h f r x hx
  obtain ⟨b, e | ⟨y, e, -⟩⟩ := registerFast_out (P := fun _ _ => True)
    (fun _ _ _ _ _ _ => ⟨.pr 0, List.mem_singleton_self _, trivial⟩) hx
  · exact ⟨b, r, e⟩
  · exact ⟨b, y, e⟩

/-- `RegisterFastIs` for every `Env Noun` whose `registerFast` is the pill's
decoded run, with no hypothesis left. -/
theorem registerFastIs_pill (env : Env Noun) (he : env.registerFast = registerFastP) :
    RegisterFastIs (fun x : Noun => x) env :=
  registerFastIs_of registerFastShape env he

/-- **The analysis part of `+ska-poke`** for registrations kept as nouns, with
`+register-fast` the pill's own decoded run: `ska_poke_ana_iff` with no
semantic hypothesis left on `+register-fast`. -/
theorem ska_poke_ana_iff_pill (env : Env Noun) (hhe : env.he = heSock) (hth : env.threshold = 32)
    (hsoft : env.softSpot = softSpotF) (hrf : env.registerFast = registerFastP)
    (root : Ident) (memo : Memo FinMap) (reg r1 r2 r3 r4 jRest lonRest hotN : Noun)
    (hregs : reg = C r1 (C r2 (C r3 (C r4 (A 0))))) (y : Noun) :
    nock (spT0 ana root r1 r2 r3 r4 jRest (memoNoun memo) lonRest hotN) spX = some y ↔
      ∃ n gr r, Ana.skaCallgraph env n root memo reg = some gr ∧
        Ana.skaPoke env n root memo reg = some r ∧
        nock (spAfter (fun x : Noun => x) root r1 r2 r3 r4 jRest lonRest hotN gr r) spRest
          = some y :=
  ska_poke_ana_iff (fun x : Noun => x) env hhe hth hsoft (registerFastIs_pill env hrf) root memo
    reg r1 r2 r3 r4 jRest lonRest hotN hregs y

end Compiler
end Formalization
