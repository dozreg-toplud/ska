import lemmas.Ska.CompHintTop
import lemmas.Ska.CompDirectMTree

/-!
# `LOKSH`: the class relation of the run with hints (README Gaps 24.12)

`LOKSH snd x` is `LOKSM x` (`CompDirectMCal.lean`) for the run with hints
`runLCH env snd true` in place of `runLCM env true`.  Its constructors are
track C's over any model (`XMd`) at `lcModMH` (below); the bridges from the
old relations on nomms without hints are in `CompHintTree.lean`.

* `LOKSH`, `LOKSM.toH` (`runLCH_eq`).
* `RunOKLB.minkAs`, `RunOKLS.minkAs`: the relation of a run for `f` holds
  for a formula `+mink` runs as `f` (`MinkAs`).
* `lcModMH` (the run with hints as an `LCMod`) and its vocabulary:
  `JNewLSH`, `LOKSFH`, `JNewLSFH`, `LOKSH.toF`, `JNewLSH.toF`, `runLCH_n7`,
  `runLCH_n4_next`, `runLCH_n3_next`, `finishLUCH_contractGB`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`LOKSM` for the run with hints** (`runLCH env snd true`): `LOKSR` (CompConsLS.lean) at that run. -/
abbrev LOKSH (snd : Nomm → NeedOrd → Bool) (x : Bool) (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop)
    (f : Noun) (nm : Nomm) : Prop :=
  LOKSR (S := S) (Map := Map) x lib N (runLCH env snd true) P f nm

/-- **`LOKSM` of a nomm without hints is `LOKSH`** (`runLCH_eq`). -/
theorem LOKSM.toH {snd : Nomm → NeedOrd → Bool} {x : Bool} {lib : Lib} {N : Needs} {env : CallEnv}
    {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : LOKSM (S := S) (Map := Map) x lib N env P f nm) (hh : nm.noHint = true) :
    LOKSH (S := S) (Map := Map) snd x lib N env P f nm :=
  ⟨fun hc hr => H.clean hc (by rwa [runLCH_eq env snd true nm hh] at hr),
   fun hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    H.run hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce
      (by rwa [runLCH_eq env snd true nm hh] at hr)⟩

/-- **`RunOKLB` for `f` holds for a formula `+mink` runs as `f`.** -/
theorem RunOKLB.minkAs {lib : Lib} {N : Needs} {P : Noun → Prop} {f f' : Noun} {L : Lazy S} {th : Jmp} {Q : Wit}
    {x : Bool} {g0 g1 : Gen Map} {nex : NextL S} (M : MinkAs lib f' f)
    (R : RunOKLB (Map := Map) lib N P f L th Q x g0 g1 nex) : RunOKLB (Map := Map) lib N P f' L th Q x g0 g1 nex where
  re := R.re
  bo := R.bo
  drop := R.drop
  keep := R.keep
  grow := R.grow
  cfr := R.cfr
  lo := R.lo
  hi := R.hi
  ent := R.ent
  regs := R.regs
  dist := R.dist
  eregs := R.eregs
  labs := R.labs
  nodup := R.nodup
  dreg := R.dreg
  nec := fun s hs hfit => by
    obtain ⟨h1, h2⟩ := R.nec s hs hfit
    refine ⟨fun gul n tm r h => ?_, fun gul tm => ?_⟩
    · obtain ⟨n', -, h'⟩ := M.fwd h
      exact h1 gul n' tm r h'
    · obtain ⟨r, hm, hb⟩ := h2 gul tm
      exact ⟨r, M.bwd hm, hb⟩
  ncond := R.ncond
  econd := R.econd
  front := R.front
  sem := fun cf hcf c ned σ Inv ν O n gul hN hS hF st t tm s0 s r hI ht hP hm => by
    obtain ⟨n', hn, h'⟩ := M.fwd hm
    exact R.sem cf hcf c ned σ Inv ν O n' gul hN hS (oracleFwd_le hF hn) st t tm s0 s r hI ht hP h'
  semB := fun cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI ht hP hA hre regs hs hn res hg => by
    obtain ⟨r, hm, hg'⟩ := R.semB cf hcf c ned σ Inv ν O gul hN hS hB st t tm s0 s hI ht hP hA hre regs hs hn res hg
    exact ⟨r, M.bwd hm, hg'⟩

/-- **`RunOKLS` for `f` holds for a formula `+mink` runs as `f`.** -/
theorem RunOKLS.minkAs {lib : Lib} {N : Needs} {P : Noun → Prop} {f f' : Noun} {L : Lazy S} {th : Jmp} {Q : Wit}
    {x : Bool} {g0 g1 : Gen Map} {nex : NextL S} (M : MinkAs lib f' f)
    (R : RunOKLS (Map := Map) lib N P f L th Q x g0 g1 nex) : RunOKLS (Map := Map) lib N P f' L th Q x g0 g1 nex :=
  { R.toRunOKLB.minkAs M with fs := R.fs }

/-! ## The run with hints as a model of the run, and its vocabulary

`lcModMH env` is `runLCH env snd true` as an `LCMod`; track C's constructors
over any model (`XMd`) are read at it.  At it: `JNewLSR`, `LOKSFR`,
`JNewLSFR` (CompConsLSCall.lean) as `JNewLSH`, `LOKSFH`, `JNewLSFH`, their
conversions `LOKSH.toF`, `JNewLSH.toF` (read by dot notation), the equations
of the cases that a proof rewrites with (`runLCH_n7`, `runLCH_n4_next`,
`runLCH_n3_next`; the others are read as `runMd_x` at `lcModMH env`), and
`finishLUCH_contractGB` (the top from `RunOKGB`). -/

section
variable {snd : Nomm → NeedOrd → Bool}

/-- **`runLCH env snd true` is a model of the run** (`LCMod`, CompLCMod.lean): the cases the
generic lemmas unfold are those of `runLC`, with `runLCH env snd true` on the parts. -/
def lcModMH (env : CallEnv) : LCMod S Map where
  env := env
  run := runLCH env snd true
  cons _ _ _ _ _ := rfl
  n0 _ _ _ _ := rfl
  n1 _ _ _ _ := rfl
  n2 _ _ _ _ _ := rfl
  n3 _ _ _ _ := rfl
  n4 _ _ _ _ := rfl
  n5 _ _ _ _ _ := rfl
  n7 _ _ _ _ _ := rfl
  n10 _ _ _ _ _ _ := rfl

/-- `runMd_n7` at `lcModMH env`. -/
theorem runLCH_n7 (env : CallEnv) (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat) :
    (runLCH env snd true sup (Nomm.n7 p q) goal region : CM Map (NextL S)) =
      (runLCH env snd true (some p) q goal region >>= fun nx => runLCH env snd true sup p nx.goal region) :=
  runMd_n7 (lcModMH (snd := snd) env) sup p q goal region

/-- `runMd_n4_next` at `lcModMH env`. -/
theorem runLCH_n4_next (env : CallEnv) (sup : Option Nomm) (p : Nomm) (L : Lazy S) (th : Jmp)
    (region : List Nat) :
    (runLCH env snd true sup (Nomm.n4 p) (CGoalL.next L th) region : CM Map (NextL S)) = (do
      let a ← collapseLazyAtomL ⟨L, th⟩
      let (pro, th') ← collPick th a
      let arg ← re
      let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
      runLCH env snd true sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region) :=
  runMd_n4_next (lcModMH (snd := snd) env) sup p L th region

/-- `runMd_n3_next` at `lcModMH env`. -/
theorem runLCH_n3_next (env : CallEnv) (sup : Option Nomm) (p : Nomm) (L : Lazy S) (th : Jmp)
    (region : List Nat) :
    (runLCH env snd true sup (Nomm.n3 p) (CGoalL.next L th) region : CM Map (NextL S)) =
      if noneEquivalentL L then runLCH env snd true sup p (CGoalL.next L th) region else (do
        let a ← collapseLazyAtomL ⟨L, th⟩
        match a with
        | Option.none => fun _ => Option.none
        | some (r, o) => do
            let (z, o') ← forl r o
            let r' ← re
            let oc ← emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩
            runLCH env snd true sup p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region) :=
  runMd_n3_next (lcModMH (snd := snd) env) sup p L th region

/-- `JNewLSR` at `runLCH env snd true`. -/
def JNewLSH (snd : Nomm → NeedOrd → Bool) (env : CallEnv) (nm : Nomm) : Prop :=
  JNewLSR (S := S) (Map := Map) (runLCH env snd true) nm

/-- `LOKSFR` at `runLCH env snd true`. -/
abbrev LOKSFH (snd : Nomm → NeedOrd → Bool) (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun)
    (nm : Nomm) : Prop :=
  LOKSFR (S := S) (Map := Map) lib N (runLCH env snd true) P f nm

/-- `JNewLSFR` at `runLCH env snd true`. -/
def JNewLSFH (snd : Nomm → NeedOrd → Bool) (env : CallEnv) (nm : Nomm) : Prop :=
  JNewLSFR (S := S) (Map := Map) (runLCH env snd true) nm

/-- `LOKSR.toF` at `lcModMH env`. -/
theorem LOKSH.toF {x : Bool} {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : LOKSH (S := S) (Map := Map) (snd := snd) x lib N env P f nm) :
    LOKSFH (S := S) (Map := Map) (snd := snd) lib N env P f nm :=
  LOKSR.toF (Md := lcModMH (snd := snd) env) H

/-- `JNewLSR.toF` at `lcModMH env`. -/
theorem JNewLSH.toF {env : CallEnv} {nm : Nomm} (h : JNewLSH (S := S) (Map := Map) (snd := snd) env nm) :
    JNewLSFH (S := S) (Map := Map) (snd := snd) env nm :=
  JNewLSR.toF (Md := lcModMH (snd := snd) env) h

/-- **`finishLUC_contractGB` for `finishLUCH`** (`contractGBQ`, with `runLCH env snd
true`): the whole-subject code of a nomm whose run for `%done` from
`gen0` meets `RunOKGB` at the needs `N` has the need `this` and meets both
halves of the contract for `N` on the subjects of `P`. -/
theorem finishLUCH_contractGB (lib : Lib) {env : CallEnv} {P : Noun → Prop} {f : Noun} {nm : Nomm} (N : Needs)
    (hR : ∀ {nex : NextL S} {gE : Gen Map},
      runLCH env snd true Option.none nm (CGoalL.done : CGoalL S) [] (gen0 : Gen Map) = some (nex, gE) →
        RunOKGB lib N P f (CGoal.done : CGoal S) gen0 gE nex)
    {c : Straight Map} (h : finishLUCH (S := S) env snd nm = some c) :
    c.need = NeedOrd.this ∧ ∀ s, P s → ContractFwd lib N s f [s] c ∧ ContractBwd lib N s f [s] c := by
  unfold finishLUCH at h
  obtain ⟨⟨nex, gE⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨o', sub⟩, g8⟩, hk, hts⟩ := Option.bind_eq_some_iff.mp h
  exact contractGBQ lib N (hR hr) hk hts

end

end Comp
end SkaModel
end Formalization
