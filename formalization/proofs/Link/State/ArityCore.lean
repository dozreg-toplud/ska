import proofs.Link.State.RetCore
import proofs.Sound.Compile.FinArity
import proofs.Sound.Interpreter.ArityOf
import proofs.Sound.Interpreter.FrameOf

/-!
# A call and a `%meaf` frame pass as many arguments as the callee takes

The parts `arity` and `frame` of `ChecksPass`, which says that no assertion of the interpreter fires
(`ArityPass`, `FramePass`, `proofs/Sound/Interpreter/ChecksParts.lean`), at the pill's model of the poke.  They are
`arityPass_of_code` (`proofs/Sound/Interpreter/ArityOf.lean`) and `framePass_of_code`
(`proofs/Sound/Interpreter/FrameOf.lean`) at the statement `arityCode` of this file, which has no run in it.

* `CoreInvariantA`: `CoreInvariantT`, and the core reads as a state with `InvAr` (`proofs/Sound/Compile/FinArity.lean`):
  every straight of the ghost table and of `mono.cache` passes, at every call by arguments and every `%hmp`, as
  many registers as the need counts that a `%dire` of the callee answers with.  The pokes keep it
  (`coreInvariantA_poke`, `coreInvariantA_fast`, from `invAr_step` and `invAr_fast`), and the pill's core has it.
* `FitA cr c`: the core reads as a state at which the code `c` has those counts.  `CntA cr a n`: the core reads as
  a state at which a `%dire` of `a` by arguments answers with code whose need counts `n` registers.  Both are kept
  by the pokes because the needs a `%dire` answers with only grow ((NEED-KEEPS)).
* `dire_ar`, `full_ar`: the code that a poke answers with is `+optimize` of an entry of a cache behind the poke
  (`Fast.step_cached`), which has the counts by `InvAr`; `+optimize` keeps them (`AR.optArm_sites`) and keeps the
  need and the count of arguments (`Opt.optArm_need`).  By arguments the count of arguments is the count of the
  need (`OptOK.count`); by subject it is one (the clause `one`).
* **`arityCode`**: `ArityCode` at `CoreInvariantA`, `FitA`, `CntA`.
* **`arityPass_pill`**, **`framePass_pill`**: the parts `arity` and `frame`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link

/-- The library of the section is the pill's, in this file only (as in `SaneCore.lean`). -/
local instance libAtA : LibAt libP := ⟨⟩

/-- **The invariant of the cores with the counts of the calls.** -/
def CoreInvariantA : Noun → Prop := fun cr => CoreInvariantT cr ∧ InvFr bridge (InvAr pillPoke) cr

/-- **The pill's `cor` has `CoreInvariantA`.** -/
theorem coreInvariantA_start : CoreInvariantA cor :=
  ⟨coreInvariantT_start, emptyN (), bridge_hd0,
    invAr_emptyN pillArms (modelEnv pillSoftSpot) pillFold pillFrozen (optArm passesH) ()⟩

/-- **A `%dire` or a `%full` poke that returns keeps `CoreInvariantA`**; both cores read as states, and the needs
a `%dire` answers with at the state before are answered at the state behind. -/
theorem coreInvariantA_poke {cr cr' : Noun} {ov : Ovum} {p : Prod TM}
    (hI : CoreInvariantA cr) (hov : DireOrFull ov) (hp : pkFr bridge pillPoke cr ov = some (p, cr')) :
    CoreInvariantA cr' ∧ ∃ st st' : SX, bridge.dec cr = some st ∧ bridge.dec cr' = some st' ∧
      pillPoke st ov = some (p, st') ∧ InvP st ∧ InvP st' ∧ InvAr pillPoke st' ∧
      SkaModel.needOf pillPoke st ≤ SkaModel.needOf pillPoke st' := by
  have hW' := Total.walkPre_of_rest Total.walkGivesOptimizerInputMono
  have hWN' := Total.walkPreN_of_rest Total.walkGivesOptimizerInput
  have hF : FinishOpt := finishOpt_of_softPre RunSpec.softPre
  obtain ⟨hT', st, st', hd, hd', hp1, hInv, hInv', -⟩ := coreInvariantT_poke hI.1 hov hp
  obtain ⟨st0, hd0, hA⟩ := hI.2
  rw [hd] at hd0
  cases hd0
  obtain ⟨hA', hle⟩ := invAr_step pillArms (softRetX_all hWN' sccFuelX) hW' hWN' hF hA hov hp1
  exact ⟨⟨hT', st', hd', hA'⟩, st, st', hd, hd', hp1, hInv, hInv', hA', hle⟩

/-- **A `%fast` poke that returns keeps `CoreInvariantA`.** -/
theorem coreInvariantA_fast {cr cr' : Noun} {r : Bool} {q : Noun} {p : Prod TM} (hI : CoreInvariantA cr)
    (hp : pkFr bridge pillPoke cr (Ovum.fast r q) = some (p, cr')) : CoreInvariantA cr' := by
  have hW := Total.walkGivesOptimizerInputMono
  have hWN := Total.walkGivesOptimizerInput
  refine ⟨coreInvariantT_fast hI.1 hp, ?_⟩
  obtain ⟨st0, hd0, hI0, -⟩ := hI.1.1.1
  obtain ⟨st1, hd1, hA⟩ := hI.2
  rw [hd0] at hd1
  cases hd1
  obtain ⟨st, st', hd, hp1, rfl⟩ := pkFr_some hp
  rw [hd0] at hd
  cases hd
  obtain ⟨-, hok'⟩ := invP_fast hW hWN hI0 (bridge.dec_ok cr st0 hd0) hp1
  exact ⟨st', bridge.dec_enc cr _ p st0 st' hd0 hok', invAr_fast pillArms hA hp1⟩

/-- **The pokes of the interpreter keep `CoreInvariantA`.** -/
theorem coreInvariantA_keep : PokeKeeps (pkFr bridge pillPoke) CoreInvariantA where
  dire := fun cr b m p cr' hI hp => (coreInvariantA_poke hI (Or.inl ⟨b, m, rfl⟩) hp).1
  full := fun cr s f p cr' hI hp => (coreInvariantA_poke hI (Or.inr ⟨s, f, rfl⟩) hp).1

/-- **The core reads as a state at which every call by arguments of the code `c` passes the count of the need a
`%dire` of its callee answers with.** -/
def FitA (cr : Noun) (c : Straight TM) : Prop :=
  ∃ st : SX, bridge.dec cr = some st ∧ AR.SitesB (ArN pillPoke st) c.blocks

/-- **The core reads as a state at which a `%dire` of `a` by arguments answers with code whose need counts `n`
registers.** -/
def CntA (cr : Noun) (a : Bell) (n : Nat) : Prop :=
  ∃ st : SX, bridge.dec cr = some st ∧ ArN pillPoke st a n

/-- **The code that a `%dire` poke answers with**: it has the counts at the state behind the poke; by subject it
takes one argument; by arguments it takes as many as its need counts. -/
theorem dire_ar {cr cr' : Noun} {a b : Bell} {m : Bool} {c : Straight TM} {n : Noun} (hK : CoreInvariantA cr)
    (e : pkFr bridge pillPoke cr (Ovum.dire a m) = some (Prod.ir b c n, cr')) :
    ∃ st st' : SX, bridge.dec cr = some st ∧ bridge.dec cr' = some st' ∧
      pillPoke st (Ovum.dire a m) = some (Prod.ir b c n, st') ∧
      AR.SitesB (ArN pillPoke st') c.blocks ∧
      (m = true → c.nargs = 1) ∧ (m = false → Comp.countArgs c.need = some c.nargs) := by
  have hStep := stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen
  obtain ⟨-, st, st', hd, hd', hp1, hInv, hInv', hA', -⟩ := coreInvariantA_poke hK (Or.inl ⟨a, m, rfl⟩) e
  have hN : InvXN (M := FinMap) (H := Unit) libP st := (hInv.1.1.at (A 0)).n
  have hN' : InvXN (M := FinMap) (H := Unit) libP st' := (hInv'.1.1.at (A 0)).n
  have hone := (hInv'.1.1.at (A 0)).w.one
  have hp0 := hp1
  simp only [pokeSF] at hp1
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hp1
  simp only [Prod.mk.injEq, Prod.ir.injEq] at he
  obtain ⟨⟨hba, rfl, -⟩, rfl⟩ := he
  obtain ⟨s0, ho, hc⟩ := Fast.step_cached hStep (lib := libP) _ (fun _ => hN) hp
  obtain ⟨-, -, Q', hQ', hq⟩ := hA'
  obtain ⟨hnd, hna⟩ := Opt.optArm_need ho
  refine ⟨st, p.2, hd, hd', hp0, ?_, fun hm => ?_, fun hm => ?_⟩
  · cases m with
    | true =>
      have hg : Treap.get p.2.cache.mono a = some s0 := by simpa using hc
      exact AR.optArm_sites (hq.mono a s0 hg) ho
    | false =>
      have hg : Treap.get p.2.cache.nary a = some s0 := by simpa using hc
      exact AR.optArm_sites (hq.nary a s0 ((hQ' libP (A 0)).sub a s0 hg)) ho
  · subst hm
    have hg : Treap.get p.2.cache.mono a = some s0 := by simpa using hc
    rw [hna]
    exact (hone a s0 hg).2
  · subst hm
    have hg : Treap.get p.2.cache.nary a = some s0 := by simpa using hc
    rw [hnd, hna]
    exact (hN'.nary a s0 hg).count

/-- **The code that a `%full` poke answers with has the counts at the state behind the poke.** -/
theorem full_ar {cr cr' : Noun} {s f : Noun} {b : Bell} {c : Straight TM} {n : Noun} (hK : CoreInvariantA cr)
    (e : pkFr bridge pillPoke cr (Ovum.full s f) = some (Prod.ir b c n, cr')) : FitA cr' c := by
  have hStep := stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen
  obtain ⟨-, st, st', hd, hd', hp1, hInv, hInv', hA', -⟩ := coreInvariantA_poke hK (Or.inr ⟨s, f, rfl⟩) e
  simp only [pokeSF] at hp1
  obtain ⟨r, hr, hp1⟩ := Option.bind_eq_some_iff.mp hp1
  rw [armsI_jetRoot] at hp1
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hp1
  simp only [Prod.mk.injEq, Prod.ir.injEq] at he
  obtain ⟨⟨-, rfl, -⟩, rfl⟩ := he
  obtain ⟨s0, ho, hc⟩ := Fast.step_cached hStep (lib := libP) _ (fun h => by cases h) hp
  have hg : Treap.get p.2.cache.mono r.1 = some s0 := by simpa using hc
  obtain ⟨-, -, Q', hQ', hq⟩ := hA'
  exact ⟨p.2, hd', AR.optArm_sites (hq.mono r.1 s0 hg) ho⟩

theorem poleCnt_of_opOK {P Q : Bell → Nat → Prop} (h : ∀ a n, P a n → Q a n) {p : Pole} (hp : AR.opOK P p) :
    PoleCnt Q p := by
  cases p <;> first | exact h _ _ hp | exact True.intro

theorem finCnt_of_finOK {P Q : Bell → Nat → Prop} (h : ∀ a n, P a n → Q a n) {t : Termin} (ht : AR.finOK P t) :
    FinCnt Q t := by
  cases t <;> first | exact h _ _ ht | exact True.intro

/-- **Every call of the code that the pokes answer with passes as many arguments as its callee takes.** -/
theorem arityCode : ArityCode (pkFr bridge pillPoke) CoreInvariantA FitA CntA where
  fit := fun c =>
    { dire := fun cr b m p cr' h hp => by
        obtain ⟨hK, st0, hd0, hf⟩ := h
        obtain ⟨hK', st, st', hd, hd', -, -, -, -, hle⟩ := coreInvariantA_poke hK (Or.inl ⟨b, m, rfl⟩) hp
        rw [hd] at hd0
        cases hd0
        exact ⟨hK', st', hd', hf.mono fun a n => ArN.mono hle⟩
      full := fun cr s f p cr' h hp => by
        obtain ⟨hK, st0, hd0, hf⟩ := h
        obtain ⟨hK', st, st', hd, hd', -, -, -, -, hle⟩ := coreInvariantA_poke hK (Or.inr ⟨s, f, rfl⟩) hp
        rw [hd] at hd0
        cases hd0
        exact ⟨hK', st', hd', hf.mono fun a n => ArN.mono hle⟩ }
  cnt := fun a n =>
    { dire := fun cr b m p cr' h hp => by
        obtain ⟨hK, st0, hd0, hf⟩ := h
        obtain ⟨hK', st, st', hd, hd', -, -, -, -, hle⟩ := coreInvariantA_poke hK (Or.inl ⟨b, m, rfl⟩) hp
        rw [hd] at hd0
        cases hd0
        exact ⟨hK', st', hd', ArN.mono hle hf⟩
      full := fun cr s f p cr' h hp => by
        obtain ⟨hK, st0, hd0, hf⟩ := h
        obtain ⟨hK', st, st', hd, hd', -, -, -, -, hle⟩ := coreInvariantA_poke hK (Or.inr ⟨s, f, rfl⟩) hp
        rw [hd] at hd0
        cases hd0
        exact ⟨hK', st', hd', ArN.mono hle hf⟩ }
  ask := fun cr a n b c m cr' hK hC e => by
    obtain ⟨st0, hd0, nd, hnd, hn⟩ := hC
    obtain ⟨st, st', hd, hd', hp1, -, -, hcount⟩ := dire_ar hK e
    rw [hd] at hd0
    cases hd0
    have hc : some c.need = some nd := by
      rw [← hnd]
      simp only [SkaModel.needOf, hp1]
    rw [← hn, ← Option.some.inj hc]
    exact (AR.cntN_of_count _ _ (hcount rfl)).symm
  site := fun cr c o b hK hF hb => by
    obtain ⟨st, hd, hs⟩ := hF
    have hbl := hs o b hb
    exact ⟨fun p hp => poleCnt_of_opOK (fun a n h => ⟨st, hd, h⟩) (hbl.2 p hp),
      finCnt_of_finOK (fun a n h => ⟨st, hd, h⟩) hbl.1⟩
  nary := fun cr a b c n cr' hK e => by
    obtain ⟨st, st', hd, hd', -, hs, -⟩ := dire_ar hK e
    exact ⟨st', hd', hs⟩
  mono := fun cr a b c n cr' hK e => by
    obtain ⟨st, st', hd, hd', -, hs, h1, -⟩ := dire_ar hK e
    exact ⟨h1 rfl, st', hd', hs⟩
  full := fun cr s f b c n cr' hK e => full_ar hK e

/-- **The part `arity`**: on the path that runs, every call of the code passes as many arguments as the code of
its callee takes. -/
theorem arityPass_pill :
    ArityPass Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt)
      (ReachI Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt) Pill.cor) :=
  arityPass_of_code Glue.libP coreInvariantA_keep
    (reachI_keeps Glue.libP coreInvariantA_keep (fun _ _ _ _ _ hI hp => coreInvariantA_fast hI hp)
      coreInvariantA_start)
    arityCode

/-- **The part `frame`**: a `%meaf` frame of a trace that `+eval-mook` renders holds as many arguments as the code
of its bell takes. -/
theorem framePass_pill :
    FramePass Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt)
      (ReachI Glue.libP (pkFr bridge pillPoke) (retsFr bridge Total.retsSt) Pill.cor) :=
  framePass_of_code Glue.libP coreInvariantA_keep
    (reachI_keeps Glue.libP coreInvariantA_keep (fun _ _ _ _ _ hI hp => coreInvariantA_fast hI hp)
      coreInvariantA_start)
    arityCode

end Top
end SkaModel
end Formalization
