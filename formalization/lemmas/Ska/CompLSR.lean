import lemmas.Ska.CompFourTop

/-!
# Track C's constructors of `LOKS` over any model of the run (generated)

Written by `tools/gen/lokr.py` from the text of track C's lemmas (the closure
of `tools/gen/lokclosure.py`); do not edit by hand.  `LCMod S Map` is a model
of the run: a call environment, a run, and the equations of the cases the
closure unfolds (those of `runLC env`).  `LOKSR`, `LOKSFR`, `JNewLSR`,
`JNewLSFR` are `LOKS`, `LOKSF`, `JNewLS`, `JNewLSF` over a run `R`; every
theorem `X` of the closure is `XMd` (`runLC_x` is `runMd_x`) over a model `Md`,
with the weak kind of a part (`kindW` gives it from the old one).  The copies
for `runLCM env true`, `runLCH env snd true` and the kind `KindU` are
instances of these.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `omega` after reducing the projections of the states. -/
local macro "romega" : tactic =>
  `(tactic| first | omega | (simp only [emitted_re, emitted_bo] at *; omega) | (dsimp only at *; omega))

/-- **A model of the run**: a call environment, a run, and the equations of
the cases of the run that the constructors of `LOKS` unfold (the text of the
cases of `runLC`, with `run` for `runLC env`). -/
structure LCMod (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] where
  env : CallEnv
  run : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)
  cons : ∀ (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.cons p q) goal region = (do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← re
            let o ← emit ⟨[], [], Termin.don r⟩
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CM Map (CGoalL S))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← emit ⟨[], [], Termin.bom Option.none⟩
          let nex2 ← run sup q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← run sup p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.next laz th => do
          let (hed, tel, o) ← splitL ⟨laz, th⟩
          let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q region
          let nex2 ← run sup q (CGoalL.next tel nexh.th) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← run sup p (CGoalL.next nexh.laz nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.done => fun _ => Option.none)
  n0 : ∀ (sup : Option Nomm) (ax : Nat) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n0 ax) goal region = (
      if ax = 0 then bombL (match goal with | CGoalL.next _ th => some th.there | _ => Option.none)
      else do
        let nex ← simpleNextL goal
        if ax = 1 then pure nex else
        match fromL ax nex.laz with
        | some laz => pure ⟨laz, nex.th⟩
        | Option.none => fun _ => Option.none)
  n2 : ∀ (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n2 p q Option.none) goal region =
      callL env (run sup p) (run sup q) p q Option.none sup goal region
  n3 : ∀ (sup : Option Nomm) (p : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n3 p) goal region = (
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then run sup p (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                let r' ← re
                let oc ← emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩
                run sup p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r z o⟩
          run sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← doneBlocks
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩
          run sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region)
  n4 : ∀ (sup : Option Nomm) (p : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n4 p) goal region = (
      match goal with
      | CGoalL.done => do
          let pro ← re
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩
          run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← re
          let arg ← re
          let o' ← emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩
          run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomL ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CM Map (Nat × Nat))
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
          run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region)
  n5 : ∀ (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n5 p q) goal region = (do
      let rp ← re
      let rq ← re
      let o ← (match goal with
        | CGoalL.pick z o => emit ⟨[], [], Termin.eqq rp rq z o⟩
        | CGoalL.done => do
            let (o0, o1) ← doneBlocks
            emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩
        | CGoalL.next laz th => do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩ : CM Map Nat)
      let nexq ← run sup q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← pastL env.cod nexq p region
      let nexp ← run sup p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyL nexp nexq.laz)
  n7 : ∀ (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat),
    run sup (Nomm.n7 p q) goal region = (do
      let nex ← run (some p) q goal region
      run sup p nex.goal region)

/-- **The kind of a part gives the weak kind** (`pastL_pure`, `totalC_of_minkEq`). -/
theorem kindW {cod : Bell → Option Bool} {lib : Lib} {P : Noun → Prop} {f : Noun} {p : Nomm}
    (h : (p.pure = true ∧ MinkEq lib P f p) ∨ hinted cod p = some true) :
    ((∀ (nex : NextL S) (region : List Nat), (pastL cod nex p region : CM Map (NextL S)) = pure nex) ∧
      TotalC lib P f) ∨ hinted cod p = some true :=
  h.imp_left fun ⟨pp, M⟩ => ⟨fun nex region => pastL_pure _ _ pp region, totalC_of_minkEq M⟩

/-- `LOKS` over any model of the run (generated by `tools/gen/lokr.py`). -/
structure LOKSR (x : Bool) (lib : Lib) (N : Needs) (R : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)) (P : Noun → Prop) (f : Noun) (nm : Nomm) : Prop where
  clean : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    Clean L.sure.ned → R sup nm (CGoalL.next L th) region g0 = some (nex, g1) → Clean nex.laz.sure.ned
  run : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    1 ≤ th.there → th.there < g0.bo → th.args = [] → th.there ∉ (entries L).map Prod.fst → Distinct L.sure.ned →
    (∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    (∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩) →
    ((entries L).map Prod.fst).Nodup →
    (∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    Flat L → Clean L.sure.ned → (∀ e ∈ entries L, Clean e.2.sure.ned) →
    R sup nm (CGoalL.next L th) region g0 = some (nex, g1) →
    (∃ Q, RunOKLS (Map := Map) lib N P f L th Q x g0 g1 nex) ∧ nex.th.there ∉ (entries nex.laz).map Prod.fst ∧
      (nex.th = th ∨ g0.bo ≤ nex.th.there) ∧ Flat nex.laz ∧ (∀ e ∈ entries nex.laz, Clean e.2.sure.ned)

/-- `runLC_n7` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem runMd_n7 (Md : LCMod S Map) (sup : Option Nomm) (p q : Nomm) (goal : CGoalL S) (region : List Nat) :
    (Md.run sup (Nomm.n7 p q) goal region : CM Map (NextL S)) =
      (Md.run (some p) q goal region >>= fun nx => Md.run sup p nx.goal region) := by
  exact Md.n7 sup p q goal region

/-- `runLC_n2_none` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem runMd_n2_none {Md : LCMod S Map} {sup : Option Nomm} {p q : Nomm} {goal : CGoalL S} {region : List Nat}
    {g0 g' : Gen Map} {nex : NextL S}
    (h : Md.run sup (Nomm.n2 p q Option.none) goal region g0 = some (nex, g')) :
    ∃ (nex0 : NextL S) (g1 : Gen Map) (out pro : Nat) (g2 : Gen Map) (o : Nat) (g3 : Gen Map)
      (nexF : NextL S) (g4 : Gen Map) (nexF' : NextL S) (g5 : Gen Map) (nexS : NextL S) (g6 : Gen Map),
      simpleNextL goal g0 = some (nex0, g1) ∧ kerf nex0 g1 = some ((out, pro), g2) ∧
      emit ⟨[], [Pole.nok g2.re (g2.re + 1) pro], Termin.hop (jmp0 out)⟩
        { { g2 with re := g2.re + 1 } with re := g2.re + 1 + 1 } = some (o, g3) ∧
      Md.run sup q (CGoalL.next (ofSure (lazyReg (g2.re + 1))) (jmp0 o)) region g3 = some (nexF, g4) ∧
      pastL Md.env.cod nexF p region g4 = some (nexF', g5) ∧
      Md.run sup p (CGoalL.next (ofSure (lazyReg g2.re)) nexF'.th) region g5 = some (nexS, g6) ∧
      copyL nexS nexF'.laz g6 = some (nex, g') := by
  simp only [Md.n2, callL, callPathL, callBlockL, callOp] at h
  obtain ⟨nex0, g1, h1, h⟩ := bind_some h
  obtain ⟨⟨out, pro⟩, g2, h2, h⟩ := bind_some h
  obtain ⟨rSub, ga, ha, h⟩ := bind_some h
  rw [re_apply] at ha
  simp only [Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  obtain ⟨rFol, gb, hb, h⟩ := bind_some h
  rw [re_apply] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨o, g3, h3, h⟩ := bind_some h
  obtain ⟨nexF, g4, h4, h⟩ := bind_some h
  obtain ⟨nexF', g5, h5, h⟩ := bind_some h
  obtain ⟨nexS, g6, h6, h⟩ := bind_some h
  exact ⟨nex0, g1, out, pro, g2, o, g3, nexF, g4, nexF', g5, nexS, g6, h1, h2, h3, h4, h5, h6, h⟩

/-- `runLC_n4_last` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem runMd_n4_last {Md : LCMod S Map} {sup : Option Nomm} {p : Nomm} {goal : CGoalL S} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} (hnp : ∀ z o, goal ≠ CGoalL.pick z o)
    (h : Md.run sup (Nomm.n4 p) goal region g0 = some (nex, g1)) :
    ∃ arg o gX, Md.run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region gX = some (nex, g1) := by
  cases goal with
  | done =>
    have e4 : (Md.run sup (Nomm.n4 p) (CGoalL.done : CGoalL S) region : CM Map (NextL S)) = (do
        let pro ← re
        let arg ← re
        let o ← emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩
        Md.run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region) := by
      exact (Md.n4 _ _ _ _).trans rfl
    rw [e4] at h
    simp only [bind_apply, re_apply, emit_apply, Option.bind_some] at h
    exact ⟨_, _, _, h⟩
  | next laz th =>
    have e4 : (Md.run sup (Nomm.n4 p) (CGoalL.next laz th) region : CM Map (NextL S)) = (do
        let a ← collapseLazyAtomL ⟨laz, th⟩
        let (pro, th') ← (match a with
          | some x => pure x
          | Option.none => do
              let r ← re
              if th.args = [] then pure (r, th.there) else fun _ => Option.none : CM Map (Nat × Nat))
        let arg ← re
        let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
        Md.run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region) := by
      exact (Md.n4 _ _ _ _).trans rfl
    rw [e4] at h
    obtain ⟨a, g2, _, h⟩ := bind_some h
    obtain ⟨_, g3, _, h⟩ := bind_some h
    simp only [bind_apply, re_apply, emit_apply, Option.bind_some] at h
    exact ⟨_, _, _, h⟩
  | pick z o => exact absurd rfl (hnp z o)

/-- `runLC_cons_done` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem runMd_cons_done (Md : LCMod S Map) (sup : Option Nomm) (p q : Nomm) (region : List Nat) :
    (Md.run sup (Nomm.cons p q) CGoalL.done region : CM Map (NextL S)) = (do
      let r ← re
      let o ← emit ⟨[], [], Termin.don r⟩
      Md.run sup (Nomm.cons p q) (CGoalL.next (ofSure (lazyReg r)) (jmp0 o)) region) := by
  simp only [Md.cons] <;> rfl

/-- `runLC_done_next` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem runMd_done_next (Md : LCMod S Map) (sup : Option Nomm) {nm : Nomm}
    (h : (∃ p q, nm = Nomm.cons p q) ∨ (∃ p q, nm = Nomm.n2 p q Option.none) ∨ (∃ ax, 1 ≤ ax ∧ nm = Nomm.n0 ax))
    (region : List Nat) (g0 : Gen Map) :
    (Md.run sup nm CGoalL.done region g0 : Option (NextL S × Gen Map)) =
      Md.run sup nm (CGoalL.next (ofSure (lazyReg g0.re)) (jmp0 g0.bo)) region
        ({ g0 with re := g0.re + 1 }.emitted ⟨[], [], Termin.don g0.re⟩) := by
  rcases h with ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩ | ⟨ax, ha, rfl⟩
  · rw [runMd_cons_done]
    simp only [bind_apply, re_apply, emit_apply, Option.bind_some]
  · simp only [Md.n2, callL, bind_apply, callPathL, callBlockL, callOp]
    rw [simpleNextL_done]
    simp only [Option.bind_some, simpleNextL, pure_apply]
  · have e : ax ≠ 0 := by omega
    simp only [Md.n0, e, if_false, bind_apply]
    rw [simpleNextL_done]
    simp only [Option.bind_some, simpleNextL, pure_apply]

/-- `JNewLS` over any model of the run (generated by `tools/gen/lokr.py`). -/
def JNewLSR (R : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)) (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    1 ≤ th.there → th.there < g0.bo → th.args = [] → th.there ∉ (entries L).map Prod.fst → Distinct L.sure.ned →
    (∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    (∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩) →
    ((entries L).map Prod.fst).Nodup →
    (∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    Flat L → Clean L.sure.ned → (∀ e ∈ entries L, Clean e.2.sure.ned) →
    R sup nm (CGoalL.next L th) region g0 = some (nex, g1) → g0.bo ≤ nex.th.there

/-- `lokS_cons_run` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_cons_runMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {fh ft : Noun}
    (hfh : ∃ x y, fh = C x y)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fh) ∨ hinted Md.env.cod p = some true)
    (Kq : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex q region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P ft) ∨ hinted Md.env.cod q = some true)
    (Jq : hinted Md.env.cod q = some true → JNewLSR (S := S) (Map := Map) Md.run q)
    (Sp : LOKSR (S := S) (Map := Map) false lib N Md.run P fh p) (Sq : LOKSR (S := S) (Map := Map) false lib N Md.run P ft q)
    {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hcount : sixCount (Nomm.cons p q) ≤ 255) (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0)
    (hcl0 : Clear g0) (hcb : CondBelow g0) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo) (hta : th.args = [])
    (ht : th.there ∉ (entries L).map Prod.fst) (hsd : Distinct L.sure.ned)
    (hsl : ∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩)
    (hnd : ((entries L).map Prod.fst).Nodup)
    (hed : ∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hfl : Flat L) (hcs : Clean L.sure.ned) (hce : ∀ e ∈ entries L, Clean e.2.sure.ned)
    (hr : Md.run sup (Nomm.cons p q) (CGoalL.next L th) region g0 = some (nex, g1)) :
    (∃ Q, RunOKLS (Map := Map) lib N P (C fh ft) L th Q false g0 g1 nex) ∧
      nex.th.there ∉ (entries nex.laz).map Prod.fst ∧ g0.bo ≤ nex.th.there ∧ Flat nex.laz ∧
      (∀ e ∈ entries nex.laz, Clean e.2.sure.ned) := by
  have e : (Md.run sup (Nomm.cons p q) (CGoalL.next L th) region : CM Map (NextL S)) = (do
        let (hed, tel, o) ← splitL ⟨L, th⟩
        let nexh ← pastL Md.env.cod ⟨hed, jmp0 o⟩ q region
        let nex2 ← Md.run sup q (CGoalL.next tel nexh.th) region
        let nex2 ← pastL Md.env.cod nex2 p region
        let nex1 ← Md.run sup p (CGoalL.next nexh.laz nex2.th) region
        copyL nex1 nex2.laz) := (Md.cons _ _ _ _ _).trans rfl
  rw [e] at hr
  obtain ⟨⟨hed, tel, o⟩, g'', hs, hr⟩ := bind_some hr
  simp only at hr
  obtain ⟨nexh, gb, hph, hr⟩ := bind_some hr
  obtain ⟨nexq, g1', h3, hr⟩ := bind_some hr
  obtain ⟨nexq', g1'', hp2, hr⟩ := bind_some hr
  obtain ⟨nexp, g2, h4, hcp⟩ := bind_some hr
  -- the two `+past`s
  have pcase : (nexh = ⟨hed, jmp0 o⟩ ∧ gb = g'' ∧ ((∀ x, FitsS hed.sure x) ∨ TotalC lib P ft)) ∨
      (hinted Md.env.cod q = some true ∧
        nexh = ⟨Lazy.mk Sure.bunt [] ((g''.bo, Lazy.mk hed.sure hed.fork []) :: hed.bond), jmp0 g''.bo⟩ ∧
        gb = (g''.emitted ⟨[], [], Termin.hop (jmp0 o)⟩).tagged g''.bo region) := by
    rcases Kq with ⟨qp, Mq⟩ | hq
    · rw [(qp _), pure_apply] at hph
      simp only [Option.some.injEq, Prod.mk.injEq] at hph
      exact Or.inl ⟨hph.1.symm, hph.2.symm, Or.inr (Mq)⟩
    · rcases pastL_hinted hq hph with ⟨x1, x2, en, es, _⟩ | ⟨x1, x2⟩
      · exact Or.inl ⟨x1, x2, Or.inl (fun x => fitsS_trivial en es x)⟩
      · exact Or.inr ⟨hq, x1, x2⟩
  have tcase : (nexq' = nexq ∧ g1'' = g1' ∧ ((∀ s, FitsS nexq.laz.sure s) ∨ TotalC lib P fh)) ∨
      (nexq' = ⟨Lazy.mk Sure.bunt [] ((g1'.bo, Lazy.mk nexq.laz.sure nexq.laz.fork []) :: nexq.laz.bond),
          jmp0 g1'.bo⟩ ∧
        g1'' = (g1'.emitted ⟨[], [], Termin.hop nexq.th⟩).tagged g1'.bo region) := by
    rcases Kp with ⟨pp, Mp⟩ | hp
    · rw [(pp _), pure_apply] at hp2
      simp only [Option.some.injEq, Prod.mk.injEq] at hp2
      exact Or.inl ⟨hp2.1.symm, hp2.2.symm, Or.inr (Mp)⟩
    · rcases pastL_hinted hp hp2 with ⟨x1, x2, en, es, _⟩ | ⟨x1, x2⟩
      · exact Or.inl ⟨x1, x2, Or.inl (fun x => fitsS_trivial en es x)⟩
      · exact Or.inr ⟨x1, x2⟩
  have eL := entries_flat hfl
  obtain ⟨sH, sT, gS, bh, bt, hsS, hSB, rfl, rfl⟩ := splitL_flat hfl hs
  -- the sure part (as `consLC_runN`)
  have hok : GoalOK g0 (CGoal.next L.sure th) := ⟨hsd, fun r hr => (hsl r hr).1⟩
  have hkg : ∀ r, NMem L.sure.ned r → HoonMap.get g0.cond r = Option.none := fun r hr => (hsl r hr).2
  obtain ⟨eo, E2, _, Mh, Mt, SP⟩ := split_ok hsS
  obtain ⟨Dh, Dt, Dht, F, B⟩ := SP hok.1 hok.2
  obtain ⟨G2, eo', lt2, _⟩ := split_down hsS h1 h2 d0
  simp only at eo'
  subst eo
  have CS := clean_split hsS hcs
  simp only at CS
  have c2 : gS.cond = g0.cond := (kc_split _).keep _ _ _ hsS
  have d2 : gS.drop = false := E2.2.2.1.trans d0
  have G2U : GrowU g0 gS := G2.toU hu
  have u2 : UpBelow gS := G2U.up hu
  have lt2' : ∀ (n : Need), (∀ y, NMem n y → NMem L.sure.ned y ∨ (g0.re ≤ y ∧ y < gS.re)) →
      ∀ y, NMem n y → y < gS.re := fun n M y hy => by
    rcases M y hy with a | ⟨_, a⟩
    · exact Nat.lt_of_lt_of_le (hok.2 y a) E2.1
    · exact a
  have cl2 : Clear gS := hcl0.growU G2U
  have cf2 : CondFresh g0 gS := condFresh_of_eq E2.1 c2
  have cb2 : CondBelow gS := cf2.below hcb
  have AS : AboveIn (fun r => HoonMap.get g0.cond r = Option.none) g0.bo gS :=
    (keepsA_split (P := fun r => HoonMap.get g0.cond r = Option.none) d0 hkg (jmpIn_nil hta)
      (fun r hr => condBelow_none hcb hr) hsS).1.ab _ (aboveIn_start _ g0)
  have BS : BelowIn g0.bo gS :=
    (keeps_split d0 (fun r hr => hok.2 r hr) (jmpIn_nil hta) hsS).1.bel _ (belowIn_start g0)
  have hfix : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < gS.re → HoonMap.get cf k = HoonMap.get g0.cond k) →
      ∀ k, g0.bo ≤ k → k < gS.bo → (HoonMap.get gS.blocks k).map (unproxyBlob cf) = HoonMap.get gS.blocks k := by
    intro cf hcf k h0 h1'
    have u0 : ∀ x, x < gS.re → unproxy cf x = unproxy g0.cond x := unproxy_agree (fun k hk => hcf k hk)
    have u1 : ∀ x, HoonMap.get g0.cond x = Option.none → unproxy g0.cond x = id x := fun x hx => unproxy_none hx
    cases hg : HoonMap.get gS.blocks k with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      rw [unproxyBlob, renBlob_congr u0 (BS k b h0 h1' hg), renBlob_congr u1 (AS k b h0 h1' hg), renBlob_id]
  have hblk : ∀ (c : Straight Map), Agree c g0 gS →
      ∀ (σ : Type) (O : Oracle σ) st regs t gul x y, FitsS sH x → FitsS sT y → HoldsN sH.ned regs x →
        HoldsN sT.ned regs y →
          GoalSem lib O c gul st (Keep g0 gS (CGoal.next L.sure th)) regs t (jmp0 g0.bo) (CGoal.next L.sure th)
            (some (C x y)) := by
    intro c hc σ O st' regs t gul x y fx fy hx hy
    refine ⟨fun _ => ?_, fun hn => absurd ((F x y).mpr ⟨fx, fy⟩) hn⟩
    obtain ⟨R', hl, u, e⟩ := B d0 c hc lib σ O st' t regs x y gul hx hy
    exact ⟨R', hl, fun r ⟨_, k⟩ => u r k, e⟩
  have hnot : ∀ x y, ¬ FitsS sH x ∨ ¬ FitsS sT y → ¬ FitsS L.sure (C x y) := fun x y hn hf => by
    rcases hn with a | a
    · exact a ((F x y).mp hf).1
    · exact a ((F x y).mp hf).2
  have Mf := fun {s gul : Noun} {n : Nat} {tm : Trace} {r : Tone} (_ : P s)
      (hm : minkF lib gul n tm s (C fh ft) = some r) => minkF_consG hfh hm
  have Mb := fun {s gul : Noun} {tm : Trace} {rh : Tone} (_ : P s) (hh : Mink lib gul tm s fh rh) =>
    mink_consG_bwd (ft := ft) hfh hh
  -- the bonds
  have hblS : ∀ e ∈ L.bond, ∃ B fin, HoonMap.get gS.blocks e.1 = some ⟨[], B, fin⟩ := fun e he => by
    obtain ⟨hlt, B, th', hb⟩ := hlab e (by rw [eL]; exact he)
    exact ⟨B, _, by rw [E2.2.2.2 _ hlt]; exact hb⟩
  obtain ⟨PB, PBP, PBo, fbh, fbt, ebh, ebt, SPL⟩ := splitAt_of_splitBs (Map := Map) (sh0 := sH) (st0 := sT) hfl.2 hSB
    d2 (by rw [← eL]; exact hnd) hblS
    (fun e he => ⟨(hed e (by rw [eL]; exact he)).1, fun x hx => by
      have := ((hed e (by rw [eL]; exact he)).2 x hx).1; have := E2.1; omega⟩)
    (fun e he => hce e (by rw [eL]; exact he))
  -- the halves
  have fH : Flat (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) :=
    flat_mk (fun e he => fbh e (List.mem_filter.mp he).1)
  have fT : Flat (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))) :=
    flat_mk (fun e he => fbt e (List.mem_filter.mp he).1)
  have eH := entries_flat fH
  have eT := entries_flat fT
  have hhl : ∀ e ∈ (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond, e.1 ∈ L.bond.map Prod.fst := fun e he => by
    rw [← ebh]; exact List.mem_map_of_mem (List.mem_filter.mp he).1
  have htl : ∀ e ∈ (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))).bond, e.1 ∈ L.bond.map Prod.fst := fun e he => by
    rw [← ebt]; exact List.mem_map_of_mem (List.mem_filter.mp he).1
  have hnL : (L.bond.map Prod.fst).Nodup := by rw [← eL]; exact hnd
  have hhn : ((mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond.map Prod.fst).Nodup :=
    (show (bh.map Prod.fst).Nodup by rw [ebh]; exact hnL).sublist (List.Sublist.map _ List.filter_sublist)
  have htn : ((mk sT [] (bt.filter fun e => !(lazyEmpty e.2))).bond.map Prod.fst).Nodup :=
    (show (bt.map Prod.fst).Nodup by rw [ebt]; exact hnL).sublist (List.Sublist.map _ List.filter_sublist)
  have labL : ∀ k, k ∈ L.bond.map Prod.fst → k < g0.bo := fun k hk => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact (hlab e (by rw [eL]; exact he)).1
  have halfE : ∀ (half : Bool) e, e ∈ (if half then (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond
      else (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))).bond) → ∃ eb ∈ L.bond, ∃ sh st,
      SplitAt (Map := Map) eb (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))
        (PB eb.1) gS.re g''.re sh st ∧ e = (eb.1, ofSure (if half then sh else st)) := by
    intro half e he
    cases half
    · simp only [Bool.false_eq_true, if_false] at he ⊢
      obtain ⟨eb, heb, ee⟩ := List.mem_map.mp (htl e he)
      obtain ⟨sh, st, SA⟩ := SPL eb heb
      rcases SA.int with a | ⟨a, _⟩
      · exact ⟨eb, heb, sh, st, SA, eq_of_label htn he a ee.symm⟩
      · exact absurd (by rw [ee]; exact List.mem_map_of_mem he) a
    · simp only [if_true] at he ⊢
      obtain ⟨eb, heb, ee⟩ := List.mem_map.mp (hhl e he)
      obtain ⟨sh, st, SA⟩ := SPL eb heb
      rcases SA.inh with a | ⟨a, _⟩
      · exact ⟨eb, heb, sh, st, SA, eq_of_label hhn he a ee.symm⟩
      · exact absurd (by rw [ee]; exact List.mem_map_of_mem he) a
  have d'' : g''.drop = false := PBP.drop.trans d2
  have u'' : UpBelow g'' := PBP.upBelow u2
  have cl'' : Clear g'' := PBP.clear cl2
  have cb'' : CondBelow g'' := PBP.condBelow cb2
  have c'' : g''.cond = g0.cond := PBP.cond.trans c2
  have bo'' : g''.bo = gS.bo := PBP.bo
  have re'' : gS.re ≤ g''.re := PBP.re
  have re0 := E2.1
  have nk'' : ∀ x, (NMem L.sure.ned x ∨ (∃ e ∈ L.bond, NMem e.2.sure.ned x) ∨ g0.re ≤ x) →
      HoonMap.get g''.cond x = Option.none := fun x hx => by
    rw [c'']
    rcases hx with a | ⟨e, he, a⟩ | a
    · exact hkg x a
    · exact ((hed e (by rw [eL]; exact he)).2 x a).2
    · exact condBelow_none hcb a
  -- the head's park, as facts about `gb` and `nexh`
  have PK : Ext g'' gb ∧ GrowU g'' gb ∧ gb.cond = g''.cond ∧ gb.re = g''.re ∧ g''.bo ≤ gb.bo ∧
      gb.drop = false ∧ (∀ k, k < g''.bo → HoonMap.get gb.blocks k = HoonMap.get g''.blocks k) ∧
      1 ≤ nexh.th.there ∧ g0.bo ≤ nexh.th.there ∧ nexh.th.there < gb.bo ∧ nexh.th.args = [] := by
    rcases pcase with ⟨rfl, rfl, _⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨Ext.refl _, GrowU.refl _, rfl, rfl, Nat.le_refl _, d'', fun _ _ => rfl, b0, Nat.le_refl _,
        by simp only [jmp0]; omega, rfl⟩
    · refine ⟨(ext_emit _ _).trans (ext_tagged _ _ _), (growU_emit (b := ⟨[], [], Termin.hop (jmp0 g0.bo)⟩)
        (fun j hj => by simp only [finJumps, List.mem_singleton] at hj; subst hj; simp only [jmp0]; omega) u'').trans
        (growU_tagged _ _ _), by rw [tagged_cond]; rfl, by simp [Gen.emitted], by simp [Gen.emitted],
        by simp [Gen.emitted, d''], fun k hk => ?_, by simp only [jmp0]; omega, by simp only [jmp0]; omega,
        by simp [jmp0, Gen.emitted], rfl⟩
      simp only [tagged_blocks, Gen.emitted, d'', Bool.false_eq_true, ↓reduceIte, HoonMap.get_put]
      rw [if_neg (by omega)]
  obtain ⟨hgb, hgbU, hgbc, hgbre, bgb, dgb, kgb, j1, j0, j2, ja⟩ := PK
  have ugb : UpBelow gb := hgbU.up u''
  have clgb : Clear gb := cl''.growU hgbU
  have cbgb : CondBelow gb := (condFresh_of_eq (by omega) hgbc).below cb''
  have HG : (nexh.th = jmp0 g0.bo ∧ nexh.laz = (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) ∧
        ((∀ x, FitsS (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).sure x) ∨ TotalC lib P ft)) ∨
      (nexh.th = jmp0 g''.bo ∧
        nexh.laz = Lazy.mk Sure.bunt [] ((g''.bo, ofSure (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).sure) :: (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond) ∧
        g''.bo < gb.bo ∧ HoonMap.get gb.blocks g''.bo = some ⟨[], [], Termin.hop (jmp0 g0.bo)⟩ ∧
        hinted Md.env.cod q = some true) := by
    rcases pcase with ⟨rfl, rfl, hf⟩ | ⟨hq, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, hf⟩
    · refine Or.inr ⟨rfl, rfl, by simp [Gen.emitted], ?_, hq⟩
      simp only [tagged_blocks, Gen.emitted, d'', Bool.false_eq_true, ↓reduceIte, HoonMap.get_put]
  -- the tail
  have hcq : sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
  have hcp' : sixCount p ≤ 255 := by simp only [sixCount] at hcount; omega
  obtain ⟨⟨Qt, Rq⟩, jq1, jq2, fq, cqE⟩ := Sq.run (sup := sup) (region := region) (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))))
    (th := nexh.th) hcq (by omega) dgb ugb clgb cbgb j1 j2 ja
    (fun hm => by
      rw [eT] at hm
      obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
      have := labL _ (htl e he); omega)
    Dt (fun x hx => ⟨by have := lt2' _ Mt x hx; omega, by rw [hgbc]; exact nk'' x (by
      rcases Mt x hx with a | a
      · exact Or.inl a
      · exact Or.inr (Or.inr a.1))⟩)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      obtain ⟨hlt, B, th', hb⟩ := hlab eb (by rw [eL]; exact heb)
      exact ⟨by omega, _, th', by rw [kgb _ (by omega)]; exact PBP.blk (by rw [E2.2.2.2 _ hlt]; exact hb)⟩)
    (by rw [eT]; exact htn)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      refine ⟨SA.dt, fun x hx => ?_⟩
      rw [hgbc]
      rcases SA.mt x hx with a | a
      · exact ⟨by have := ((hed eb (by rw [eL]; exact heb)).2 x a).1; omega, nk'' x (Or.inr (Or.inl ⟨eb, heb, a⟩))⟩
      · exact ⟨by omega, nk'' x (Or.inr (Or.inr (by omega)))⟩)
    fT CS.2
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      exact SA.ct) h3
  have JQ : hinted Md.env.cod q = some true → gb.bo ≤ nexq.th.there := fun hq => Jq hq (sup := sup) (region := region) (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))))
    (th := nexh.th) hcq (by omega) dgb ugb clgb cbgb j1 j2 ja
    (fun hm => by
      rw [eT] at hm
      obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
      have := labL _ (htl e he); omega)
    Dt (fun x hx => ⟨by have := lt2' _ Mt x hx; omega, by rw [hgbc]; exact nk'' x (by
      rcases Mt x hx with a | a
      · exact Or.inl a
      · exact Or.inr (Or.inr a.1))⟩)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      obtain ⟨hlt, B, th', hb⟩ := hlab eb (by rw [eL]; exact heb)
      exact ⟨by omega, _, th', by rw [kgb _ (by omega)]; exact PBP.blk (by rw [E2.2.2.2 _ hlt]; exact hb)⟩)
    (by rw [eT]; exact htn)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      refine ⟨SA.dt, fun x hx => ?_⟩
      rw [hgbc]
      rcases SA.mt x hx with a | a
      · exact ⟨by have := ((hed eb (by rw [eL]; exact heb)).2 x a).1; omega, nk'' x (Or.inr (Or.inl ⟨eb, heb, a⟩))⟩
      · exact ⟨by omega, nk'' x (Or.inr (Or.inr (by omega)))⟩)
    fT CS.2
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      exact SA.ct) h3
  have bq0 := Rq.bo
  -- the tail with its `+past`
  have Rq' : RunOKLS (Map := Map) lib N P ft (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))) nexh.th Qt false gb g1'' nexq' := by
    rcases tcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩
    · exact Rq
    · exact Rq.past (fun r hr => by have := lt2' _ Mt r hr; omega) (fun e he => by
        rw [eT] at he; have := labL _ (htl e he); omega) ja (Rq.drop.trans dgb) (Rq.grow.up ugb) region
  have fq' : Flat nexq'.laz ∧ (∀ e ∈ entries nexq'.laz, Clean e.2.sure.ned) ∧ Clean nexq'.laz.sure.ned ∧
      ((∀ s, FitsS nexq'.laz.sure s) ∨ TotalC lib P fh) := by
    rcases tcase with ⟨rfl, rfl, hf⟩ | ⟨rfl, rfl⟩
    · exact ⟨fq, cqE, Sq.clean (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))) CS.2 h3, hf⟩
    · have fl : Flat (Lazy.mk (Sure.bunt : Sure S) [] ((g1'.bo, Lazy.mk nexq.laz.sure nexq.laz.fork []) ::
          nexq.laz.bond)) := flat_mk (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · show Lazy.mk nexq.laz.sure nexq.laz.fork [] = ofSure nexq.laz.sure
          rw [fq.1]; rfl
        · exact fq.2 e he)
      refine ⟨fl, fun e he => ?_, trivial, Or.inl (fun s => fitsS_bunt s)⟩
      rw [entries_flat fl] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Sq.clean (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))) CS.2 h3
      · exact cqE e (by rw [entries_flat fq]; exact he)
  have JT : nexq'.th.there ∉ (entries nexh.laz).map Prod.fst ∧ g0.bo ≤ nexq'.th.there := by
    have tq : g0.bo ≤ nexq'.th.there ∧
        (hinted Md.env.cod q = some true → gb.bo ≤ nexq'.th.there) := by
      rcases tcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, fun hq => JQ hq⟩
        rcases jq2 with a | a
        · rw [a]; exact j0
        · omega
      · simp only [jmp0]; exact ⟨by omega, fun _ => by omega⟩
    refine ⟨fun hm => ?_, tq.1⟩
    obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
    have fLh : Flat nexh.laz := by
      rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
      · exact fH
      · exact flat_mk (fun e he => by
          rcases List.mem_cons.mp he with rfl | he
          · rfl
          · exact fbh e (List.mem_filter.mp he).1)
    rw [entries_flat fLh] at he
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, e3, -, hq⟩
    · rw [e1] at he; have := labL _ (hhl e he); have := tq.1; omega
    · rw [e1] at he
      rcases List.mem_cons.mp he with rfl | he
      · have := tq.2 hq; simp at ee; omega
      · have := labL _ (hhl e he); have := tq.1; omega
  -- the head's goal
  have fLh : Flat nexh.laz := by
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
    · exact fH
    · exact flat_mk (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact fbh e (List.mem_filter.mp he).1)
  have eLh := entries_flat fLh
  have mH : ∀ e ∈ entries nexh.laz, e ∈ entries (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) ∨
      (e = (g''.bo, ofSure sH) ∧ g''.bo < gb.bo ∧
        HoonMap.get gb.blocks g''.bo = some ⟨[], [], Termin.hop (jmp0 g0.bo)⟩) := fun e he => by
    rw [eLh] at he
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, e2, e3, -⟩
    · rw [e1] at he; exact Or.inl (by rw [eH]; exact he)
    · rw [e1] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr ⟨rfl, e2, e3⟩
      · exact Or.inl (by rw [eH]; exact he)
  have sLh : nexh.laz.sure = sH ∨ nexh.laz.sure = Sure.bunt := by
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have nLh : ((entries nexh.laz).map Prod.fst).Nodup := by
    rw [eLh]
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
    · exact hhn
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, hhn⟩
      obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
      have ee' : e.1 = g''.bo := ee
      have := labL _ (hhl e he); omega
  have cLh : Clean nexh.laz.sure.ned := by
    rcases sLh with e | e <;> rw [e]
    · exact CS.1
    · trivial
  -- the head
  have u1 : UpBelow g1'' := Rq'.grow.up ugb
  have cl1 : Clear g1'' := clgb.growU Rq'.grow
  have cb1 : CondBelow g1'' := Rq'.cfr.below cbgb
  have hq1 := Rq'.lo
  have hq2 := Rq'.hi
  have rq := Rq'.re
  have bq := Rq'.bo
  have regH : ∀ x, NMem sH.ned x → x < g1''.re ∧ HoonMap.get g1''.cond x = Option.none := fun x hx =>
    ⟨by have := lt2' _ Mh x hx; omega, by
      rw [Rq'.cfr.get_lt (by have := lt2' _ Mh x hx; omega), hgbc]
      exact nk'' x (by
        rcases Mh x hx with a | a
        · exact Or.inl a
        · exact Or.inr (Or.inr a.1))⟩
  obtain ⟨⟨Qh, Rp⟩, jp1, jp2, fp, cpE⟩ := Sp.run (sup := sup) (region := region) (L := nexh.laz) hcp' (by omega)
    (Rq'.drop.trans dgb) u1 cl1 cb1 hq1 hq2 (nextArgs_nil Rq'.ent ja) JT.1
    (by rcases sLh with e | e <;> rw [e]
        · exact Dh
        · trivial)
    (fun x hx => by
      rcases sLh with e | e <;> rw [e] at hx
      · exact regH x hx
      · simp [Sure.bunt, NMem] at hx)
    (fun e he => by
      rcases mH e he with he | ⟨rfl, lt, hb⟩
      · rw [eH] at he
        obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE true e he
        obtain ⟨hlt, B, th', hb⟩ := hlab eb (by rw [eL]; exact heb)
        have hb'' : HoonMap.get gb.blocks eb.1 = some ⟨[], PB eb.1 ++ B, Termin.hop th'⟩ := by
          rw [kgb _ (by omega)]; exact PBP.blk (by rw [E2.2.2.2 _ hlt]; exact hb)
        refine ⟨by omega, ?_⟩
        by_cases hm : eb.1 ∈ (entries (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))).map Prod.fst
        · obtain ⟨e0, h0, e0e⟩ := List.mem_map.mp hm
          obtain ⟨F0, hF0, -⟩ := Rq'.front e0 h0
          rw [← e0e] at hb''
          exact ⟨_, th', by rw [← e0e]; exact hF0 _ _ hb''⟩
        · exact ⟨_, th', by rw [Rq'.keep _ (by omega) hm]; exact hb''⟩
      · refine ⟨by omega, [], jmp0 g0.bo, ?_⟩
        rw [Rq'.keep _ lt (fun hm => by
          rw [eT] at hm
          obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
          have := labL _ (htl e he); omega)]
        exact hb)
    nLh
    (fun e he => by
      rcases mH e he with he | ⟨rfl, -, -⟩
      · rw [eH] at he
        obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE true e he
        refine ⟨SA.dh, fun x hx => ?_⟩
        rcases SA.mh x hx with a | a
        · have := ((hed eb (by rw [eL]; exact heb)).2 x a).1
          exact ⟨by omega, by rw [Rq'.cfr.get_lt (by omega), hgbc]; exact nk'' x (Or.inr (Or.inl ⟨eb, heb, a⟩))⟩
        · exact ⟨by omega, by rw [Rq'.cfr.get_lt (by omega), hgbc]; exact nk'' x (Or.inr (Or.inr (by omega)))⟩
      · exact ⟨Dh, regH⟩)
    fLh cLh
    (fun e he => by
      rcases mH e he with he | ⟨rfl, -, -⟩
      · rw [eH] at he
        obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE true e he
        exact SA.ch
      · exact CS.1) h4
  -- the copy
  obtain ⟨n, g3', r, hc, hM, rfl⟩ := copyL_flat' fp fq'.1 hcp
  obtain ⟨R, hth, eth, fR, cR, lR⟩ := pairLS_ok (Fin := fun _ _ _ x y r => r = Tone.zero (C x y))
    (FinB := fun _ _ x y r => r = Tone.zero (C x y)) (hed := mk sH [] (bh.filter fun e => !(lazyEmpty e.2)))
    (tel := mk sT [] (bt.filter fun e => !(lazyEmpty e.2))) Mf Mb (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    hfl hnL hkg
    (fun e he => ⟨(hlab e (by rw [eL]; exact he)).1, (hlab e (by rw [eL]; exact he)).2,
      (hed e (by rw [eL]; exact he)).1, (hed e (by rw [eL]; exact he)).2⟩)
    hok E2 G2U c2 hcb Mh Mt Dht PBP PBo fH fT SPL hhl htl hhn htn hgb hgbU hgbc hgbre
    (HG.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)) fq'.2.2.2
    Rq' Rp fq'.1 fp fq'.2.1 cpE fq'.2.2.1 (Sp.clean (L := nexh.laz) cLh h4) hc hM hu d0 hfix
    (fun _ _ _ x y r hn hr => Or.inr ⟨C x y, hr, hnot x y hn⟩)
    (fun _ _ x y hn => ⟨_, rfl, Or.inr ⟨C x y, rfl, hnot x y hn⟩⟩)
    (fun c hc σ Inv ν O n gul hS hF st' regs t tm x y n' r _ hI htr fx fy hx hy hr => by
      subst hr
      exact goalSemC_of_goalSem hI htr _ (some (C x y)) (hblk c hc σ O st' regs t gul x y fx fy hx hy))
    (fun c hc σ Inv ν O gul hS hB st' regs t tm x y hI htr fx fy hx hy res _ =>
      ⟨_, rfl, goalSemC_of_goalSem hI htr _ (some (C x y)) (hblk c hc σ O st' regs t gul x y fx fy hx hy)⟩)
  refine ⟨⟨_, R⟩, fun hm => ?_, hth, fR, cR⟩
  obtain ⟨e', he', ee⟩ := List.mem_map.mp hm
  have := lR e' he'
  have hthe : (pairRes n r nexq'.laz.bond nexp.laz.bond).th = n.th := rfl
  rw [hthe, eth] at ee
  simp only [jmp0] at ee
  omega

/-- `lokS_consS` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_consSMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {fh ft : Noun}
    (hfh : ∃ x y, fh = C x y)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fh) ∨ hinted Md.env.cod p = some true)
    (Kq : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex q region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P ft) ∨ hinted Md.env.cod q = some true)
    (Jq : hinted Md.env.cod q = some true → JNewLSR (S := S) (Map := Map) Md.run q)
    (Sp : LOKSR (S := S) (Map := Map) false lib N Md.run P fh p) (Sq : LOKSR (S := S) (Map := Map) false lib N Md.run P ft q) :
    LOKSR (S := S) (Map := Map) false lib N Md.run P (C fh ft) (Nomm.cons p q) := by
  refine ⟨fun {sup L th region g0 g1 nex} hc hr => ?_, fun hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed
    hfl hcs hce hr => (fun ⟨a, b, c, d, e⟩ => ⟨a, b, Or.inr c, d, e⟩)
      (lokS_cons_runMd lib Md hfh Kp Kq Jq Sp Sq hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl
        hlab hnd hed hfl hcs hce hr)⟩
  have e : (Md.run sup (Nomm.cons p q) (CGoalL.next L th) region : CM Map (NextL S)) = (do
        let (hed, tel, o) ← splitL ⟨L, th⟩
        let nexh ← pastL Md.env.cod ⟨hed, jmp0 o⟩ q region
        let nex2 ← Md.run sup q (CGoalL.next tel nexh.th) region
        let nex2 ← pastL Md.env.cod nex2 p region
        let nex1 ← Md.run sup p (CGoalL.next nexh.laz nex2.th) region
        copyL nex1 nex2.laz) := (Md.cons _ _ _ _ _).trans rfl
  rw [e] at hr
  obtain ⟨⟨hed, tel, o⟩, g'', hs, hr⟩ := bind_some hr
  simp only at hr
  obtain ⟨nexh, gb, hph, hr⟩ := bind_some hr
  obtain ⟨nexq, g1', h3, hr⟩ := bind_some hr
  obtain ⟨nexq', g1'', hp2, hr⟩ := bind_some hr
  obtain ⟨nexp, g2, h4, hcp⟩ := bind_some hr
  unfold splitL at hs
  obtain ⟨o', g5, h5, hs⟩ := bind_some hs
  obtain ⟨⟨hd', tl'⟩, g6, h6, hs⟩ := bind_some hs
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hs
  have CS := clean_splitLoop h6 hc
  -- the head's goal: `hed` or the bunt of `+past`
  have ch : Clean nexh.laz.sure.ned := by
    rcases Kq with ⟨qp, -⟩ | hq
    · rw [(qp _), pure_apply] at hph
      simp only [Option.some.injEq, Prod.mk.injEq] at hph
      rw [← hph.1]; exact CS.1
    · rcases pastL_hinted hq hph with ⟨x1, -⟩ | ⟨x1, -⟩
      · rw [x1]; exact CS.1
      · rw [x1]; trivial
  have cq := Sq.clean CS.2 h3
  have cq' : Clean nexq'.laz.sure.ned := by
    rcases Kp with ⟨pp, -⟩ | hp
    · rw [(pp _), pure_apply] at hp2
      simp only [Option.some.injEq, Prod.mk.injEq] at hp2
      rw [← hp2.1]; exact cq
    · rcases pastL_hinted hp hp2 with ⟨x1, -⟩ | ⟨x1, -⟩
      · rw [x1]; exact cq
      · rw [x1]; trivial
  have cp := Sp.clean ch h4
  unfold copyL at hcp
  obtain ⟨oc, g7, h7, hcp⟩ := bind_some hcp
  obtain ⟨laz, g8, h8, hcp⟩ := bind_some hcp
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hcp
  obtain ⟨rfl, rfl⟩ := hcp
  exact clean_copyLazyL h8 cp cq'

/-- `jNewLS_cons` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem jNewLS_consMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {fh ft : Noun}
    (hfh : ∃ x y, fh = C x y)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fh) ∨ hinted Md.env.cod p = some true)
    (Kq : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex q region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P ft) ∨ hinted Md.env.cod q = some true)
    (Jq : hinted Md.env.cod q = some true → JNewLSR (S := S) (Map := Map) Md.run q)
    (Sp : LOKSR (S := S) (Map := Map) false lib N Md.run P fh p) (Sq : LOKSR (S := S) (Map := Map) false lib N Md.run P ft q) :
    JNewLSR (S := S) (Map := Map) Md.run (Nomm.cons p q) :=
  fun hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (lokS_cons_runMd lib Md hfh Kp Kq Jq Sp Sq hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs
      hce hr).2.2.1

/-- `lokS_seven` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_sevenMd {lib : Lib} {N : Needs} {Md : LCMod S Map} {P : Noun → Prop} {fb fc : Noun} {p q : Nomm}
    (Lq : LOKSR (S := S) (Map := Map) false lib N Md.run (Img lib P fb) fc q)
    (Lp : LOKSR (S := S) (Map := Map) false lib N Md.run P fb p) :
    LOKSR (S := S) (Map := Map) false lib N Md.run P (n3 (A 7) fb fc) (Nomm.n7 p q) := by
  refine ⟨fun {sup L th region g0 g1 nex} hc hr => ?_, fun {sup L th region g0 g2 nex} hcount b0 d0 hu hcl hcb
    h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr => ?_⟩
  · rw [runMd_n7] at hr
    obtain ⟨nx, ga, e1, e2⟩ := bind_some hr
    exact Lp.clean (Lq.clean hc e1) e2
  · rw [runMd_n7] at hr
    obtain ⟨nx, g1, hq, hp⟩ := bind_some hr
    have cq : sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
    have cp : sixCount p ≤ 255 := by simp only [sixCount] at hcount; omega
    obtain ⟨⟨Qq, Rq⟩, qne, qj, qfl, qec⟩ :=
      Lq.run cq b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hq
    have qc := Lq.clean hcl' hq
    have hargs : nx.th.args = [] := by
      rcases Rq.ent with ⟨_, _, _, ha⟩ | e
      · exact ha
      · simp only [GoalJ] at e; rw [e]; exact hta
    have q1 := Rq.re
    have q2 := Rq.bo
    obtain ⟨⟨Qp, Rp⟩, pne, pj, pfl, pec⟩ := Lp.run (sup := sup) (L := nx.laz) (th := nx.th) (region := region) cp
      (by omega) (Rq.drop.trans d0) (Rq.grow.up hu) (Clear.growU hcl Rq.grow) (Rq.cfr.below hcb)
      Rq.lo Rq.hi hargs qne Rq.dist
      (fun x hx => ⟨by
        rcases Rq.regs x hx with h | h
        · have := (hsl x h).1; omega
        · exact h.2, Rq.ncond x hx⟩)
      (fun e he => ⟨by
        rcases (Rq.labs e he).1 with h | h
        · obtain ⟨e0, he0, e1⟩ := List.mem_map.mp h
          have := (hlab e0 he0).1; rw [e1] at this; omega
        · exact h.2, (Rq.labs e he).2⟩) Rq.nodup
      (fun e he => ⟨(Rq.eregs e he).1, fun x hx => ⟨by
        rcases (Rq.eregs e he).2 x hx with ⟨e0, he0, h⟩ | h | h
        · have := ((hed e0 he0).2 x h).1; omega
        · have := (hsl x h).1; omega
        · exact h.2, Rq.econd e he x hx⟩⟩) qfl qc qec hp
    refine ⟨⟨_, runOKLS_seven Rq Rp (fun r hr => (hsl r hr).1) (fun e he => (hlab e he).1)
      (fun e he r hr => hr.elim)⟩, pne, ?_, pfl, pec⟩
    rcases pj with e | e
    · rw [e]; exact qj
    · exact Or.inr (by have := Rp.bo; omega)

/-- `jNewLS_seven` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem jNewLS_sevenMd {lib : Lib} {N : Needs} {Md : LCMod S Map} {P : Noun → Prop} {fb fc : Noun} {p q : Nomm}
    (Lq : LOKSR (S := S) (Map := Map) false lib N Md.run (Img lib P fb) fc q)
    (Lp : LOKSR (S := S) (Map := Map) false lib N Md.run P fb p)
    (Jq : hinted Md.env.cod q = some true → JNewLSR (S := S) (Map := Map) Md.run q)
    (Jp : hinted Md.env.cod p = some true → JNewLSR (S := S) (Map := Map) Md.run p)
    (hh : hinted Md.env.cod (Nomm.n7 p q) = some true) : JNewLSR (S := S) (Map := Map) Md.run (Nomm.n7 p q) := by
  intro sup L th region g0 g2 nex hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr
  rw [runMd_n7] at hr
  obtain ⟨nx, g1, hq, hp⟩ := bind_some hr
  have cq : sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
  have cp : sixCount p ≤ 255 := by simp only [sixCount] at hcount; omega
  obtain ⟨⟨Qq, Rq⟩, qne, qj, qfl, qec⟩ :=
    Lq.run cq b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hq
  have qc := Lq.clean hcl' hq
  have hargs : nx.th.args = [] := by
    rcases Rq.ent with ⟨_, _, _, ha⟩ | e
    · exact ha
    · simp only [GoalJ] at e; rw [e]; exact hta
  have q1 := Rq.re
  have q2 := Rq.bo
  have A1 : ∀ x, NMem nx.laz.sure.ned x → x < g1.re ∧ HoonMap.get g1.cond x = Option.none := fun x hx => ⟨by
      rcases Rq.regs x hx with h | h
      · have := (hsl x h).1; omega
      · exact h.2, Rq.ncond x hx⟩
  have A2 : ∀ e ∈ entries nx.laz, e.1 < g1.bo ∧ ∃ B th', HoonMap.get g1.blocks e.1 = some ⟨[], B, Termin.hop th'⟩ :=
    fun e he => ⟨by
      rcases (Rq.labs e he).1 with h | h
      · obtain ⟨e0, he0, e1⟩ := List.mem_map.mp h
        have := (hlab e0 he0).1; rw [e1] at this; omega
      · exact h.2, (Rq.labs e he).2⟩
  have A3 : ∀ e ∈ entries nx.laz, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g1.re ∧ HoonMap.get g1.cond x = Option.none := fun e he =>
    ⟨(Rq.eregs e he).1, fun x hx => ⟨by
      rcases (Rq.eregs e he).2 x hx with ⟨e0, he0, h⟩ | h | h
      · have := ((hed e0 he0).2 x h).1; omega
      · have := (hsl x h).1; omega
      · exact h.2, Rq.econd e he x hx⟩⟩
  have pj := (Lp.run (sup := sup) (L := nx.laz) (th := nx.th) (region := region) cp
    (by omega) (Rq.drop.trans d0) (Rq.grow.up hu) (Clear.growU hcl Rq.grow) (Rq.cfr.below hcb)
    Rq.lo Rq.hi hargs qne Rq.dist A1 A2 Rq.nodup A3 qfl qc qec hp).2.2.1
  by_cases hq' : hinted Md.env.cod q = some true
  · have jq := Jq hq' cq b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hq
    rcases pj with e | e
    · rw [e]; exact jq
    · omega
  · have hp' : hinted Md.env.cod p = some true := by
      simp only [hinted] at hh
      cases e : hinted Md.env.cod p with
      | none => rw [e] at hh; cases hh
      | some b => cases b with
        | true => rfl
        | false => rw [e] at hh; exact absurd hh hq'
    have jp := Jp hp' (sup := sup) (L := nx.laz) (th := nx.th) (region := region) cp
      (by omega) (Rq.drop.trans d0) (Rq.grow.up hu) (Clear.growU hcl Rq.grow) (Rq.cfr.below hcb)
      Rq.lo Rq.hi hargs qne Rq.dist A1 A2 Rq.nodup A3 qfl qc qec hp
    omega

/-- `LOKSF` over any model of the run (generated by `tools/gen/lokr.py`). -/
structure LOKSFR (lib : Lib) (N : Needs) (R : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)) (P : Noun → Prop) (f : Noun) (nm : Nomm) : Prop where
  clean : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    Clean L.sure.ned → R sup nm (CGoalL.next L th) region g0 = some (nex, g1) → Clean nex.laz.sure.ned
  run : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    FlagFree L → sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    1 ≤ th.there → th.there < g0.bo → th.args = [] → th.there ∉ (entries L).map Prod.fst → Distinct L.sure.ned →
    (∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    (∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩) →
    ((entries L).map Prod.fst).Nodup →
    (∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    Flat L → Clean L.sure.ned → (∀ e ∈ entries L, Clean e.2.sure.ned) →
    R sup nm (CGoalL.next L th) region g0 = some (nex, g1) →
    (∃ Q, RunOKLS (Map := Map) lib N P f L th Q false g0 g1 nex) ∧ nex.th.there ∉ (entries nex.laz).map Prod.fst ∧
      (nex.th = th ∨ g0.bo ≤ nex.th.there) ∧ Flat nex.laz ∧ (∀ e ∈ entries nex.laz, Clean e.2.sure.ned)

/-- `LOKS.toF` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem LOKSR.toF {x : Bool} {lib : Lib} {N : Needs} {Md : LCMod S Map} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : LOKSR (S := S) (Map := Map) x lib N Md.run P f nm) : LOKSFR (S := S) (Map := Map) lib N Md.run P f nm :=
  ⟨H.clean, fun hF hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (fun ⟨⟨Q, R⟩, a, b, c, d⟩ => ⟨⟨Q, R.unflag hF⟩, a, b, c, d⟩)
      (H.run hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr)⟩

/-- `JNewLSF` over any model of the run (generated by `tools/gen/lokr.py`). -/
def JNewLSFR (R : Option Nomm → Nomm → CGoalL S → List Nat → CM Map (NextL S)) (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    FlagFree L → sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    1 ≤ th.there → th.there < g0.bo → th.args = [] → th.there ∉ (entries L).map Prod.fst → Distinct L.sure.ned →
    (∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    (∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩) →
    ((entries L).map Prod.fst).Nodup →
    (∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) →
    Flat L → Clean L.sure.ned → (∀ e ∈ entries L, Clean e.2.sure.ned) →
    R sup nm (CGoalL.next L th) region g0 = some (nex, g1) → g0.bo ≤ nex.th.there

/-- `JNewLS.toF` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem JNewLSR.toF {Md : LCMod S Map} {nm : Nomm} (h : JNewLSR (S := S) (Map := Map) Md.run nm) :
    JNewLSFR (S := S) (Map := Map) Md.run nm :=
  fun _ hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    h hc b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr

/-- `runLC_n4_next` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem runMd_n4_next (Md : LCMod S Map) (sup : Option Nomm) (p : Nomm) (L : Lazy S) (th : Jmp)
    (region : List Nat) :
    (Md.run sup (Nomm.n4 p) (CGoalL.next L th) region : CM Map (NextL S)) = (do
      let a ← collapseLazyAtomL ⟨L, th⟩
      let (pro, th') ← collPick th a
      let arg ← re
      let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
      Md.run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region) := by
  exact (Md.n4 _ _ _ _).trans rfl

/-- `four_pre` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem four_preMd {Md : LCMod S Map} {sup : Option Nomm} {p : Nomm} {L : Lazy S} {th : Jmp} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} (d0 : g0.drop = false) (hcb : CondBelow g0)
    (hnr : ∀ x, NMem L.sure.ned x → x < g0.re) (hnc : ∀ x, NMem L.sure.ned x → HoonMap.get g0.cond x = Option.none)
    (hn : ((entries L).map Prod.fst).Nodup)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B fin, HoonMap.get g0.blocks e.1 = some ⟨[], B, fin⟩)
    (hen : ∀ e ∈ entries L, NB g0.re e.2.sure.ned) (b0 : 1 ≤ g0.bo) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo)
    (hr : Md.run sup (Nomm.n4 p) (CGoalL.next L th) region g0 = some (nex, g1)) :
    ∃ (a : Option (Nat × Nat)) (gA : Gen Map) (d th' : Nat) (g2 gE : Gen Map),
      collapseLazyAtomL ⟨L, th⟩ g0 = some (a, gA) ∧ collPick th a gA = some ((d, th'), g2) ∧
      gE = ({ g2 with re := g2.re + 1 } : Gen Map).emitted ⟨[], [Pole.inc g2.re d], Termin.hop (jmp0 th')⟩ ∧
      CollPre L th g0 g2 d th' ∧ 1 ≤ th' ∧ th' < g2.bo ∧
      gE.re = g2.re + 1 ∧ gE.bo = g2.bo + 1 ∧ gE.cond = g2.cond ∧ gE.drop = false ∧ Ext g2 gE ∧ Grow g2 gE ∧
      HoonMap.get gE.blocks g2.bo = some ⟨[], [Pole.inc g2.re d], Termin.hop (jmp0 th')⟩ ∧
      Md.run sup p (CGoalL.next (ofSure (lazyReg g2.re)) (jmp0 g2.bo)) region gE = some (nex, g1) := by
  rw [runMd_n4_next] at hr
  obtain ⟨a, gA, hc2, h⟩ := bind_some hr
  obtain ⟨⟨d, th'⟩, g2, hm, h⟩ := bind_some h
  have CP := collapsePre_spec hc2 hm d0 hcb hnr hnc hn hlab hen
  simp only [bind_apply, pure_apply, Option.bind_some, re_apply, emit_apply] at h
  obtain ⟨g3, hg3⟩ : ∃ g3 : Gen Map, g3 = { g2 with re := g2.re + 1 } := ⟨_, rfl⟩
  obtain ⟨blk, hblk⟩ : ∃ blk : Blob, blk = ⟨[], [Pole.inc g2.re d], Termin.hop (jmp0 th')⟩ := ⟨_, rfl⟩
  obtain ⟨gE, hgE⟩ : ∃ gE : Gen Map, gE = g3.emitted blk := ⟨_, rfl⟩
  have hbo3 : g3.bo = g2.bo := by rw [hg3]
  have hre3 : g3.re = g2.re + 1 := by rw [hg3]
  have hcn3 : g3.cond = g2.cond := by rw [hg3]
  have hdr3 : g3.drop = false := by rw [hg3]; exact CP.drop.trans d0
  rw [← hg3, ← hblk, ← hgE] at h
  have c1 := CP.le
  have c2 := CP.bo1
  have hth' : 1 ≤ th' ∧ th' < g2.bo := by
    rcases CP.shape with ⟨e, eb, -⟩ | ⟨e, eb, -⟩ <;> (rw [e]; omega)
  have G2E : Grow g2 gE := by
    have g23 : Grow g2 g3 := by rw [hg3]; exact grow_re g2
    have g3E : Grow g3 gE := by
      rw [hgE]; refine grow_emit ?_
      rw [hblk]; exact jumpsBelow_hop (j := jmp0 th') hth'.1 (by simp only [jmp0]; omega)
    exact g23.trans g3E
  refine ⟨a, gA, d, th', g2, gE, hc2, hm, by rw [hgE, hg3, hblk], CP, hth'.1, hth'.2, by rw [hgE, emitted_re, hre3], by rw [hgE, emitted_bo, hbo3],
    by rw [hgE, ← hcn3]; rfl, by rw [hgE, emitted_drop]; exact hdr3,
    by rw [hgE, hg3]; exact (ext_re _).trans (ext_emit _ _), G2E,
    by rw [hgE, ← hbo3, emitted_get g3 blk hdr3, hblk], h⟩

/-- `lokS_four_run` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_four_runMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC4 lib P f fb) (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p)
    {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hcount : sixCount (Nomm.n4 p) ≤ 255) (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0)
    (hcl0 : Clear g0) (hcb : CondBelow g0) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo) (hta : th.args = [])
    (ht : th.there ∉ (entries L).map Prod.fst) (hsd : Distinct L.sure.ned)
    (hsl : ∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩)
    (hnd : ((entries L).map Prod.fst).Nodup)
    (hed : ∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hr : Md.run sup (Nomm.n4 p) (CGoalL.next L th) region g0 = some (nex, g1)) :
    (∃ Q, RunOKLS (Map := Map) lib N P f L th Q true g0 g1 nex) ∧
      nex.th.there ∉ (entries nex.laz).map Prod.fst ∧ g0.bo ≤ nex.th.there ∧ Flat nex.laz ∧
      (∀ e ∈ entries nex.laz, Clean e.2.sure.ned) := by
  obtain ⟨-, -, d, th', g2, gE, -, -, -, CP, -, -, hreE, hboE, hcnE, hdE, E2E, G2E, hbE, h⟩ := four_preMd d0 hcb
    (fun x hx => (hsl x hx).1) (fun x hx => (hsl x hx).2) hnd
    (fun e he => ⟨(hlab e he).1, by obtain ⟨B, th'', hb⟩ := (hlab e he).2; exact ⟨B, _, hb⟩⟩)
    (fun e he x hx => ((hed e he).2 x hx).1) b0 h1 h2 hr
  have c1 := CP.le
  have c2 := CP.bo1
  have GU2 : GrowU g0 g2 := CP.grow.toU hu
  have hu2 : UpBelow g2 := GU2.up hu
  have GU : GrowU g2 gE := G2E.toU hu2
  have cb2 : CondBelow g2 := CP.pfor.1.below hcb
  have cbE : CondBelow gE := fun x hx => by rw [hcnE] at hx; have := cb2 x hx; omega
  have eR : entries (ofSure (lazyReg g2.re : Sure S)) = [] := entries_ofSure _
  obtain ⟨⟨Qp, Rp⟩, pne, pj, pfl, pec⟩ := Sp.run (sup := sup) (L := ofSure (lazyReg g2.re)) (th := jmp0 g2.bo)
    (region := region) (Or.inr eR) (by simpa only [sixCount] using hcount) (by omega) hdE (GU.up hu2)
    ((hcl0.growU GU2).growU GU) cbE
    (by simp only [jmp0]; omega) (by simp only [jmp0]; omega) rfl (by rw [eR]; simp) trivial
    (fun x hx => by
      simp only [lazyReg, ofSure, NMem] at hx; subst hx
      exact ⟨by omega, by rw [hcnE]; exact condBelow_none cb2 (Nat.le_refl _)⟩)
    (fun e he => by rw [eR] at he; cases he) (by rw [eR]; simp) (fun e he => by rw [eR] at he; cases he)
    (flat_ofSure _) trivial (fun e he => by rw [eR] at he; cases he) h
  have RA := incLB (Map := Map) M (g2 := g2) (g3 := gE) (pro := d) (th' := th') CP.rlt CP.rkey cb2 hreE hboE hcnE
    E2E GU hbE Rp.toRunOKLB
  have hfr : ∀ e ∈ entries nex.laz, ∀ x, NMem e.2.sure.ned x → g2.re ≤ x := fun e he x hx => by
    rcases (Rp.eregs e he).2 x hx with ⟨e0, h0, _⟩ | h | h
    · rw [eR] at h0; cases h0
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h; omega
    · omega
  have RS := collLS (Map := Map) CP hu (fun e he => (hlab e he).1) (fun x hx => (hsl x hx).1)
    (fun e he x hx => (hed e he).2 x hx) hfr RA
  refine ⟨⟨_, RS⟩, pne, ?_, pfl, pec⟩
  rcases pj with e | e
  · rw [e]; simp only [jmp0]; omega
  · omega

/-- `lokS_four` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_fourMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC4 lib P f fb) (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) :
    LOKSR (S := S) (Map := Map) true lib N Md.run P f (Nomm.n4 p) := by
  refine ⟨fun {sup L th region g0 g1 nex} hc hr => ?_, fun {sup L th region g0 g1 nex} hcount b0 d0 hu hcl hcb
    h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr => ?_⟩
  · obtain ⟨arg, o, gX, h⟩ := runMd_n4_last (fun z o h => by cases h) hr
    exact Sp.clean (L := ofSure (lazyReg arg)) trivial h
  · obtain ⟨H, ne, j, fl, ec⟩ := lokS_four_runMd lib Md M Sp hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd
      hed hr
    exact ⟨H, ne, Or.inr j, fl, ec⟩

/-- `jNewLS_four` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem jNewLS_fourMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC4 lib P f fb) (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) :
    JNewLSR (S := S) (Map := Map) Md.run (Nomm.n4 p) := by
  intro sup L th region g0 g1 nex hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr
  exact (lokS_four_runMd lib Md M Sp hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hr).2.2.1

/-- `lokS_cons_runF` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_cons_runFMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {fh ft : Noun}
    (hfh : ∃ x y, fh = C x y)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fh) ∨ hinted Md.env.cod p = some true)
    (Kq : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex q region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P ft) ∨ hinted Md.env.cod q = some true)
    (Jq : hinted Md.env.cod q = some true → JNewLSFR (S := S) (Map := Map) Md.run q)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fh p) (Sq : LOKSFR (S := S) (Map := Map) lib N Md.run P ft q)
    {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hF : FlagFree L) (hcount : sixCount (Nomm.cons p q) ≤ 255) (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0)
    (hcl0 : Clear g0) (hcb : CondBelow g0) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo) (hta : th.args = [])
    (ht : th.there ∉ (entries L).map Prod.fst) (hsd : Distinct L.sure.ned)
    (hsl : ∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩)
    (hnd : ((entries L).map Prod.fst).Nodup)
    (hed : ∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hfl : Flat L) (hcs : Clean L.sure.ned) (hce : ∀ e ∈ entries L, Clean e.2.sure.ned)
    (hr : Md.run sup (Nomm.cons p q) (CGoalL.next L th) region g0 = some (nex, g1)) :
    (∃ Q, RunOKLS (Map := Map) lib N P (C fh ft) L th Q false g0 g1 nex) ∧
      nex.th.there ∉ (entries nex.laz).map Prod.fst ∧ g0.bo ≤ nex.th.there ∧ Flat nex.laz ∧
      (∀ e ∈ entries nex.laz, Clean e.2.sure.ned) := by
  have e : (Md.run sup (Nomm.cons p q) (CGoalL.next L th) region : CM Map (NextL S)) = (do
        let (hed, tel, o) ← splitL ⟨L, th⟩
        let nexh ← pastL Md.env.cod ⟨hed, jmp0 o⟩ q region
        let nex2 ← Md.run sup q (CGoalL.next tel nexh.th) region
        let nex2 ← pastL Md.env.cod nex2 p region
        let nex1 ← Md.run sup p (CGoalL.next nexh.laz nex2.th) region
        copyL nex1 nex2.laz) := (Md.cons _ _ _ _ _).trans rfl
  rw [e] at hr
  obtain ⟨⟨hed, tel, o⟩, g'', hs, hr⟩ := bind_some hr
  simp only at hr
  obtain ⟨nexh, gb, hph, hr⟩ := bind_some hr
  obtain ⟨nexq, g1', h3, hr⟩ := bind_some hr
  obtain ⟨nexq', g1'', hp2, hr⟩ := bind_some hr
  obtain ⟨nexp, g2, h4, hcp⟩ := bind_some hr
  -- the two `+past`s
  have pcase : (nexh = ⟨hed, jmp0 o⟩ ∧ gb = g'' ∧ ((∀ x, FitsS hed.sure x) ∨ TotalC lib P ft)) ∨
      (hinted Md.env.cod q = some true ∧
        nexh = ⟨Lazy.mk Sure.bunt [] ((g''.bo, Lazy.mk hed.sure hed.fork []) :: hed.bond), jmp0 g''.bo⟩ ∧
        gb = (g''.emitted ⟨[], [], Termin.hop (jmp0 o)⟩).tagged g''.bo region) := by
    rcases Kq with ⟨qp, Mq⟩ | hq
    · rw [(qp _), pure_apply] at hph
      simp only [Option.some.injEq, Prod.mk.injEq] at hph
      exact Or.inl ⟨hph.1.symm, hph.2.symm, Or.inr (Mq)⟩
    · rcases pastL_hinted hq hph with ⟨x1, x2, en, es, _⟩ | ⟨x1, x2⟩
      · exact Or.inl ⟨x1, x2, Or.inl (fun x => fitsS_trivial en es x)⟩
      · exact Or.inr ⟨hq, x1, x2⟩
  have tcase : (nexq' = nexq ∧ g1'' = g1' ∧ ((∀ s, FitsS nexq.laz.sure s) ∨ TotalC lib P fh)) ∨
      (nexq' = ⟨Lazy.mk Sure.bunt [] ((g1'.bo, Lazy.mk nexq.laz.sure nexq.laz.fork []) :: nexq.laz.bond),
          jmp0 g1'.bo⟩ ∧
        g1'' = (g1'.emitted ⟨[], [], Termin.hop nexq.th⟩).tagged g1'.bo region) := by
    rcases Kp with ⟨pp, Mp⟩ | hp
    · rw [(pp _), pure_apply] at hp2
      simp only [Option.some.injEq, Prod.mk.injEq] at hp2
      exact Or.inl ⟨hp2.1.symm, hp2.2.symm, Or.inr (Mp)⟩
    · rcases pastL_hinted hp hp2 with ⟨x1, x2, en, es, _⟩ | ⟨x1, x2⟩
      · exact Or.inl ⟨x1, x2, Or.inl (fun x => fitsS_trivial en es x)⟩
      · exact Or.inr ⟨x1, x2⟩
  have eL := entries_flat hfl
  obtain ⟨sH, sT, gS, bh, bt, hsS, hSB, rfl, rfl⟩ := splitL_flat hfl hs
  -- the sure part (as `consLC_runN`)
  have hok : GoalOK g0 (CGoal.next L.sure th) := ⟨hsd, fun r hr => (hsl r hr).1⟩
  have hkg : ∀ r, NMem L.sure.ned r → HoonMap.get g0.cond r = Option.none := fun r hr => (hsl r hr).2
  obtain ⟨eo, E2, _, Mh, Mt, SP⟩ := split_ok hsS
  obtain ⟨Dh, Dt, Dht, F, B⟩ := SP hok.1 hok.2
  obtain ⟨G2, eo', lt2, _⟩ := split_down hsS h1 h2 d0
  simp only at eo'
  subst eo
  have CS := clean_split hsS hcs
  simp only at CS
  have c2 : gS.cond = g0.cond := (kc_split _).keep _ _ _ hsS
  have d2 : gS.drop = false := E2.2.2.1.trans d0
  have G2U : GrowU g0 gS := G2.toU hu
  have u2 : UpBelow gS := G2U.up hu
  have lt2' : ∀ (n : Need), (∀ y, NMem n y → NMem L.sure.ned y ∨ (g0.re ≤ y ∧ y < gS.re)) →
      ∀ y, NMem n y → y < gS.re := fun n M y hy => by
    rcases M y hy with a | ⟨_, a⟩
    · exact Nat.lt_of_lt_of_le (hok.2 y a) E2.1
    · exact a
  have cl2 : Clear gS := hcl0.growU G2U
  have cf2 : CondFresh g0 gS := condFresh_of_eq E2.1 c2
  have cb2 : CondBelow gS := cf2.below hcb
  have AS : AboveIn (fun r => HoonMap.get g0.cond r = Option.none) g0.bo gS :=
    (keepsA_split (P := fun r => HoonMap.get g0.cond r = Option.none) d0 hkg (jmpIn_nil hta)
      (fun r hr => condBelow_none hcb hr) hsS).1.ab _ (aboveIn_start _ g0)
  have BS : BelowIn g0.bo gS :=
    (keeps_split d0 (fun r hr => hok.2 r hr) (jmpIn_nil hta) hsS).1.bel _ (belowIn_start g0)
  have hfix : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < gS.re → HoonMap.get cf k = HoonMap.get g0.cond k) →
      ∀ k, g0.bo ≤ k → k < gS.bo → (HoonMap.get gS.blocks k).map (unproxyBlob cf) = HoonMap.get gS.blocks k := by
    intro cf hcf k h0 h1'
    have u0 : ∀ x, x < gS.re → unproxy cf x = unproxy g0.cond x := unproxy_agree (fun k hk => hcf k hk)
    have u1 : ∀ x, HoonMap.get g0.cond x = Option.none → unproxy g0.cond x = id x := fun x hx => unproxy_none hx
    cases hg : HoonMap.get gS.blocks k with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      rw [unproxyBlob, renBlob_congr u0 (BS k b h0 h1' hg), renBlob_congr u1 (AS k b h0 h1' hg), renBlob_id]
  have hblk : ∀ (c : Straight Map), Agree c g0 gS →
      ∀ (σ : Type) (O : Oracle σ) st regs t gul x y, FitsS sH x → FitsS sT y → HoldsN sH.ned regs x →
        HoldsN sT.ned regs y →
          GoalSem lib O c gul st (Keep g0 gS (CGoal.next L.sure th)) regs t (jmp0 g0.bo) (CGoal.next L.sure th)
            (some (C x y)) := by
    intro c hc σ O st' regs t gul x y fx fy hx hy
    refine ⟨fun _ => ?_, fun hn => absurd ((F x y).mpr ⟨fx, fy⟩) hn⟩
    obtain ⟨R', hl, u, e⟩ := B d0 c hc lib σ O st' t regs x y gul hx hy
    exact ⟨R', hl, fun r ⟨_, k⟩ => u r k, e⟩
  have hnot : ∀ x y, ¬ FitsS sH x ∨ ¬ FitsS sT y → ¬ FitsS L.sure (C x y) := fun x y hn hf => by
    rcases hn with a | a
    · exact a ((F x y).mp hf).1
    · exact a ((F x y).mp hf).2
  have Mf := fun {s gul : Noun} {n : Nat} {tm : Trace} {r : Tone} (_ : P s)
      (hm : minkF lib gul n tm s (C fh ft) = some r) => minkF_consG hfh hm
  have Mb := fun {s gul : Noun} {tm : Trace} {rh : Tone} (_ : P s) (hh : Mink lib gul tm s fh rh) =>
    mink_consG_bwd (ft := ft) hfh hh
  -- the bonds
  have hblS : ∀ e ∈ L.bond, ∃ B fin, HoonMap.get gS.blocks e.1 = some ⟨[], B, fin⟩ := fun e he => by
    obtain ⟨hlt, B, th', hb⟩ := hlab e (by rw [eL]; exact he)
    exact ⟨B, _, by rw [E2.2.2.2 _ hlt]; exact hb⟩
  obtain ⟨PB, PBP, PBo, fbh, fbt, ebh, ebt, SPL⟩ := splitAt_of_splitBs (Map := Map) (sh0 := sH) (st0 := sT) hfl.2 hSB
    d2 (by rw [← eL]; exact hnd) hblS
    (fun e he => ⟨(hed e (by rw [eL]; exact he)).1, fun x hx => by
      have := ((hed e (by rw [eL]; exact he)).2 x hx).1; have := E2.1; omega⟩)
    (fun e he => hce e (by rw [eL]; exact he))
  -- the halves
  have fH : Flat (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) :=
    flat_mk (fun e he => fbh e (List.mem_filter.mp he).1)
  have fT : Flat (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))) :=
    flat_mk (fun e he => fbt e (List.mem_filter.mp he).1)
  have eH := entries_flat fH
  have eT := entries_flat fT
  have hhl : ∀ e ∈ (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond, e.1 ∈ L.bond.map Prod.fst := fun e he => by
    rw [← ebh]; exact List.mem_map_of_mem (List.mem_filter.mp he).1
  have htl : ∀ e ∈ (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))).bond, e.1 ∈ L.bond.map Prod.fst := fun e he => by
    rw [← ebt]; exact List.mem_map_of_mem (List.mem_filter.mp he).1
  have hnL : (L.bond.map Prod.fst).Nodup := by rw [← eL]; exact hnd
  have hhn : ((mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond.map Prod.fst).Nodup :=
    (show (bh.map Prod.fst).Nodup by rw [ebh]; exact hnL).sublist (List.Sublist.map _ List.filter_sublist)
  have htn : ((mk sT [] (bt.filter fun e => !(lazyEmpty e.2))).bond.map Prod.fst).Nodup :=
    (show (bt.map Prod.fst).Nodup by rw [ebt]; exact hnL).sublist (List.Sublist.map _ List.filter_sublist)
  have labL : ∀ k, k ∈ L.bond.map Prod.fst → k < g0.bo := fun k hk => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact (hlab e (by rw [eL]; exact he)).1
  have halfE : ∀ (half : Bool) e, e ∈ (if half then (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond
      else (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))).bond) → ∃ eb ∈ L.bond, ∃ sh st,
      SplitAt (Map := Map) eb (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))
        (PB eb.1) gS.re g''.re sh st ∧ e = (eb.1, ofSure (if half then sh else st)) := by
    intro half e he
    cases half
    · simp only [Bool.false_eq_true, if_false] at he ⊢
      obtain ⟨eb, heb, ee⟩ := List.mem_map.mp (htl e he)
      obtain ⟨sh, st, SA⟩ := SPL eb heb
      rcases SA.int with a | ⟨a, _⟩
      · exact ⟨eb, heb, sh, st, SA, eq_of_label htn he a ee.symm⟩
      · exact absurd (by rw [ee]; exact List.mem_map_of_mem he) a
    · simp only [if_true] at he ⊢
      obtain ⟨eb, heb, ee⟩ := List.mem_map.mp (hhl e he)
      obtain ⟨sh, st, SA⟩ := SPL eb heb
      rcases SA.inh with a | ⟨a, _⟩
      · exact ⟨eb, heb, sh, st, SA, eq_of_label hhn he a ee.symm⟩
      · exact absurd (by rw [ee]; exact List.mem_map_of_mem he) a
  have d'' : g''.drop = false := PBP.drop.trans d2
  have u'' : UpBelow g'' := PBP.upBelow u2
  have cl'' : Clear g'' := PBP.clear cl2
  have cb'' : CondBelow g'' := PBP.condBelow cb2
  have c'' : g''.cond = g0.cond := PBP.cond.trans c2
  have bo'' : g''.bo = gS.bo := PBP.bo
  have re'' : gS.re ≤ g''.re := PBP.re
  have re0 := E2.1
  have nk'' : ∀ x, (NMem L.sure.ned x ∨ (∃ e ∈ L.bond, NMem e.2.sure.ned x) ∨ g0.re ≤ x) →
      HoonMap.get g''.cond x = Option.none := fun x hx => by
    rw [c'']
    rcases hx with a | ⟨e, he, a⟩ | a
    · exact hkg x a
    · exact ((hed e (by rw [eL]; exact he)).2 x a).2
    · exact condBelow_none hcb a
  -- the head's park, as facts about `gb` and `nexh`
  have PK : Ext g'' gb ∧ GrowU g'' gb ∧ gb.cond = g''.cond ∧ gb.re = g''.re ∧ g''.bo ≤ gb.bo ∧
      gb.drop = false ∧ (∀ k, k < g''.bo → HoonMap.get gb.blocks k = HoonMap.get g''.blocks k) ∧
      1 ≤ nexh.th.there ∧ g0.bo ≤ nexh.th.there ∧ nexh.th.there < gb.bo ∧ nexh.th.args = [] := by
    rcases pcase with ⟨rfl, rfl, _⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨Ext.refl _, GrowU.refl _, rfl, rfl, Nat.le_refl _, d'', fun _ _ => rfl, b0, Nat.le_refl _,
        by simp only [jmp0]; omega, rfl⟩
    · refine ⟨(ext_emit _ _).trans (ext_tagged _ _ _), (growU_emit (b := ⟨[], [], Termin.hop (jmp0 g0.bo)⟩)
        (fun j hj => by simp only [finJumps, List.mem_singleton] at hj; subst hj; simp only [jmp0]; omega) u'').trans
        (growU_tagged _ _ _), by rw [tagged_cond]; rfl, by simp [Gen.emitted], by simp [Gen.emitted],
        by simp [Gen.emitted, d''], fun k hk => ?_, by simp only [jmp0]; omega, by simp only [jmp0]; omega,
        by simp [jmp0, Gen.emitted], rfl⟩
      simp only [tagged_blocks, Gen.emitted, d'', Bool.false_eq_true, ↓reduceIte, HoonMap.get_put]
      rw [if_neg (by omega)]
  obtain ⟨hgb, hgbU, hgbc, hgbre, bgb, dgb, kgb, j1, j0, j2, ja⟩ := PK
  have ugb : UpBelow gb := hgbU.up u''
  have clgb : Clear gb := cl''.growU hgbU
  have cbgb : CondBelow gb := (condFresh_of_eq (by omega) hgbc).below cb''
  have HG : (nexh.th = jmp0 g0.bo ∧ nexh.laz = (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) ∧
        ((∀ x, FitsS (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).sure x) ∨ TotalC lib P ft)) ∨
      (nexh.th = jmp0 g''.bo ∧
        nexh.laz = Lazy.mk Sure.bunt [] ((g''.bo, ofSure (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).sure) :: (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond) ∧
        g''.bo < gb.bo ∧ HoonMap.get gb.blocks g''.bo = some ⟨[], [], Termin.hop (jmp0 g0.bo)⟩ ∧
        hinted Md.env.cod q = some true) := by
    rcases pcase with ⟨rfl, rfl, hf⟩ | ⟨hq, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, hf⟩
    · refine Or.inr ⟨rfl, rfl, by simp [Gen.emitted], ?_, hq⟩
      simp only [tagged_blocks, Gen.emitted, d'', Bool.false_eq_true, ↓reduceIte, HoonMap.get_put]
  -- the parts' goals are flag-free
  have FT : FlagFree (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))) := by
    rcases hF with h | h
    · exact Or.inl (by simp only [sure_mk]; exact (split_none hsS h).2)
    · right; rw [eT]; simp only [bond_mk]
      have hb : L.bond = [] := by rw [← eL]; exact h
      have : bt.map Prod.fst = [] := by rw [ebt, hb]; rfl
      simp [List.map_eq_nil_iff.mp this]
  have FH : FlagFree nexh.laz := by
    rcases HG with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e]
    · rcases hF with h | h
      · exact Or.inl (by simp only [sure_mk]; exact (split_none hsS h).1)
      · right; rw [eH]; simp only [bond_mk]
        have hb : L.bond = [] := by rw [← eL]; exact h
        have : bh.map Prod.fst = [] := by rw [ebh, hb]; rfl
        simp [List.map_eq_nil_iff.mp this]
    · exact Or.inl rfl
  -- the tail
  have hcq : sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
  have hcp' : sixCount p ≤ 255 := by simp only [sixCount] at hcount; omega
  obtain ⟨⟨Qt, Rq⟩, jq1, jq2, fq, cqE⟩ := Sq.run (sup := sup) (region := region) (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))))
    (th := nexh.th) FT hcq (by omega) dgb ugb clgb cbgb j1 j2 ja
    (fun hm => by
      rw [eT] at hm
      obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
      have := labL _ (htl e he); omega)
    Dt (fun x hx => ⟨by have := lt2' _ Mt x hx; omega, by rw [hgbc]; exact nk'' x (by
      rcases Mt x hx with a | a
      · exact Or.inl a
      · exact Or.inr (Or.inr a.1))⟩)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      obtain ⟨hlt, B, th', hb⟩ := hlab eb (by rw [eL]; exact heb)
      exact ⟨by omega, _, th', by rw [kgb _ (by omega)]; exact PBP.blk (by rw [E2.2.2.2 _ hlt]; exact hb)⟩)
    (by rw [eT]; exact htn)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      refine ⟨SA.dt, fun x hx => ?_⟩
      rw [hgbc]
      rcases SA.mt x hx with a | a
      · exact ⟨by have := ((hed eb (by rw [eL]; exact heb)).2 x a).1; omega, nk'' x (Or.inr (Or.inl ⟨eb, heb, a⟩))⟩
      · exact ⟨by omega, nk'' x (Or.inr (Or.inr (by omega)))⟩)
    fT CS.2
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      exact SA.ct) h3
  have JQ : hinted Md.env.cod q = some true → gb.bo ≤ nexq.th.there := fun hq => Jq hq (sup := sup) (region := region) (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))))
    (th := nexh.th) FT hcq (by omega) dgb ugb clgb cbgb j1 j2 ja
    (fun hm => by
      rw [eT] at hm
      obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
      have := labL _ (htl e he); omega)
    Dt (fun x hx => ⟨by have := lt2' _ Mt x hx; omega, by rw [hgbc]; exact nk'' x (by
      rcases Mt x hx with a | a
      · exact Or.inl a
      · exact Or.inr (Or.inr a.1))⟩)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      obtain ⟨hlt, B, th', hb⟩ := hlab eb (by rw [eL]; exact heb)
      exact ⟨by omega, _, th', by rw [kgb _ (by omega)]; exact PBP.blk (by rw [E2.2.2.2 _ hlt]; exact hb)⟩)
    (by rw [eT]; exact htn)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      refine ⟨SA.dt, fun x hx => ?_⟩
      rw [hgbc]
      rcases SA.mt x hx with a | a
      · exact ⟨by have := ((hed eb (by rw [eL]; exact heb)).2 x a).1; omega, nk'' x (Or.inr (Or.inl ⟨eb, heb, a⟩))⟩
      · exact ⟨by omega, nk'' x (Or.inr (Or.inr (by omega)))⟩)
    fT CS.2
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      exact SA.ct) h3
  have bq0 := Rq.bo
  -- the tail with its `+past`
  have Rq' : RunOKLS (Map := Map) lib N P ft (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))) nexh.th Qt false gb g1'' nexq' := by
    rcases tcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩
    · exact Rq
    · exact Rq.past (fun r hr => by have := lt2' _ Mt r hr; omega) (fun e he => by
        rw [eT] at he; have := labL _ (htl e he); omega) ja (Rq.drop.trans dgb) (Rq.grow.up ugb) region
  have fq' : Flat nexq'.laz ∧ (∀ e ∈ entries nexq'.laz, Clean e.2.sure.ned) ∧ Clean nexq'.laz.sure.ned ∧
      ((∀ s, FitsS nexq'.laz.sure s) ∨ TotalC lib P fh) := by
    rcases tcase with ⟨rfl, rfl, hf⟩ | ⟨rfl, rfl⟩
    · exact ⟨fq, cqE, Sq.clean (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))) CS.2 h3, hf⟩
    · have fl : Flat (Lazy.mk (Sure.bunt : Sure S) [] ((g1'.bo, Lazy.mk nexq.laz.sure nexq.laz.fork []) ::
          nexq.laz.bond)) := flat_mk (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · show Lazy.mk nexq.laz.sure nexq.laz.fork [] = ofSure nexq.laz.sure
          rw [fq.1]; rfl
        · exact fq.2 e he)
      refine ⟨fl, fun e he => ?_, trivial, Or.inl (fun s => fitsS_bunt s)⟩
      rw [entries_flat fl] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Sq.clean (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))) CS.2 h3
      · exact cqE e (by rw [entries_flat fq]; exact he)
  have JT : nexq'.th.there ∉ (entries nexh.laz).map Prod.fst ∧ g0.bo ≤ nexq'.th.there := by
    have tq : g0.bo ≤ nexq'.th.there ∧
        (hinted Md.env.cod q = some true → gb.bo ≤ nexq'.th.there) := by
      rcases tcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, fun hq => JQ hq⟩
        rcases jq2 with a | a
        · rw [a]; exact j0
        · omega
      · simp only [jmp0]; exact ⟨by omega, fun _ => by omega⟩
    refine ⟨fun hm => ?_, tq.1⟩
    obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
    have fLh : Flat nexh.laz := by
      rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
      · exact fH
      · exact flat_mk (fun e he => by
          rcases List.mem_cons.mp he with rfl | he
          · rfl
          · exact fbh e (List.mem_filter.mp he).1)
    rw [entries_flat fLh] at he
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, e3, -, hq⟩
    · rw [e1] at he; have := labL _ (hhl e he); have := tq.1; omega
    · rw [e1] at he
      rcases List.mem_cons.mp he with rfl | he
      · have := tq.2 hq; simp at ee; omega
      · have := labL _ (hhl e he); have := tq.1; omega
  -- the head's goal
  have fLh : Flat nexh.laz := by
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
    · exact fH
    · exact flat_mk (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact fbh e (List.mem_filter.mp he).1)
  have eLh := entries_flat fLh
  have mH : ∀ e ∈ entries nexh.laz, e ∈ entries (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) ∨
      (e = (g''.bo, ofSure sH) ∧ g''.bo < gb.bo ∧
        HoonMap.get gb.blocks g''.bo = some ⟨[], [], Termin.hop (jmp0 g0.bo)⟩) := fun e he => by
    rw [eLh] at he
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, e2, e3, -⟩
    · rw [e1] at he; exact Or.inl (by rw [eH]; exact he)
    · rw [e1] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr ⟨rfl, e2, e3⟩
      · exact Or.inl (by rw [eH]; exact he)
  have sLh : nexh.laz.sure = sH ∨ nexh.laz.sure = Sure.bunt := by
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have nLh : ((entries nexh.laz).map Prod.fst).Nodup := by
    rw [eLh]
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
    · exact hhn
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, hhn⟩
      obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
      have ee' : e.1 = g''.bo := ee
      have := labL _ (hhl e he); omega
  have cLh : Clean nexh.laz.sure.ned := by
    rcases sLh with e | e <;> rw [e]
    · exact CS.1
    · trivial
  -- the head
  have u1 : UpBelow g1'' := Rq'.grow.up ugb
  have cl1 : Clear g1'' := clgb.growU Rq'.grow
  have cb1 : CondBelow g1'' := Rq'.cfr.below cbgb
  have hq1 := Rq'.lo
  have hq2 := Rq'.hi
  have rq := Rq'.re
  have bq := Rq'.bo
  have regH : ∀ x, NMem sH.ned x → x < g1''.re ∧ HoonMap.get g1''.cond x = Option.none := fun x hx =>
    ⟨by have := lt2' _ Mh x hx; omega, by
      rw [Rq'.cfr.get_lt (by have := lt2' _ Mh x hx; omega), hgbc]
      exact nk'' x (by
        rcases Mh x hx with a | a
        · exact Or.inl a
        · exact Or.inr (Or.inr a.1))⟩
  obtain ⟨⟨Qh, Rp⟩, jp1, jp2, fp, cpE⟩ := Sp.run (sup := sup) (region := region) (L := nexh.laz) FH hcp' (by omega)
    (Rq'.drop.trans dgb) u1 cl1 cb1 hq1 hq2 (nextArgs_nil Rq'.ent ja) JT.1
    (by rcases sLh with e | e <;> rw [e]
        · exact Dh
        · trivial)
    (fun x hx => by
      rcases sLh with e | e <;> rw [e] at hx
      · exact regH x hx
      · simp [Sure.bunt, NMem] at hx)
    (fun e he => by
      rcases mH e he with he | ⟨rfl, lt, hb⟩
      · rw [eH] at he
        obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE true e he
        obtain ⟨hlt, B, th', hb⟩ := hlab eb (by rw [eL]; exact heb)
        have hb'' : HoonMap.get gb.blocks eb.1 = some ⟨[], PB eb.1 ++ B, Termin.hop th'⟩ := by
          rw [kgb _ (by omega)]; exact PBP.blk (by rw [E2.2.2.2 _ hlt]; exact hb)
        refine ⟨by omega, ?_⟩
        by_cases hm : eb.1 ∈ (entries (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))).map Prod.fst
        · obtain ⟨e0, h0, e0e⟩ := List.mem_map.mp hm
          obtain ⟨F0, hF0, -⟩ := Rq'.front e0 h0
          rw [← e0e] at hb''
          exact ⟨_, th', by rw [← e0e]; exact hF0 _ _ hb''⟩
        · exact ⟨_, th', by rw [Rq'.keep _ (by omega) hm]; exact hb''⟩
      · refine ⟨by omega, [], jmp0 g0.bo, ?_⟩
        rw [Rq'.keep _ lt (fun hm => by
          rw [eT] at hm
          obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
          have := labL _ (htl e he); omega)]
        exact hb)
    nLh
    (fun e he => by
      rcases mH e he with he | ⟨rfl, -, -⟩
      · rw [eH] at he
        obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE true e he
        refine ⟨SA.dh, fun x hx => ?_⟩
        rcases SA.mh x hx with a | a
        · have := ((hed eb (by rw [eL]; exact heb)).2 x a).1
          exact ⟨by omega, by rw [Rq'.cfr.get_lt (by omega), hgbc]; exact nk'' x (Or.inr (Or.inl ⟨eb, heb, a⟩))⟩
        · exact ⟨by omega, by rw [Rq'.cfr.get_lt (by omega), hgbc]; exact nk'' x (Or.inr (Or.inr (by omega)))⟩
      · exact ⟨Dh, regH⟩)
    fLh cLh
    (fun e he => by
      rcases mH e he with he | ⟨rfl, -, -⟩
      · rw [eH] at he
        obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE true e he
        exact SA.ch
      · exact CS.1) h4
  -- the copy
  obtain ⟨n, g3', r, hc, hM, rfl⟩ := copyL_flat' fp fq'.1 hcp
  obtain ⟨R, hth, eth, fR, cR, lR⟩ := pairLS_ok (Fin := fun _ _ _ x y r => r = Tone.zero (C x y))
    (FinB := fun _ _ x y r => r = Tone.zero (C x y)) (hed := mk sH [] (bh.filter fun e => !(lazyEmpty e.2)))
    (tel := mk sT [] (bt.filter fun e => !(lazyEmpty e.2))) Mf Mb (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    hfl hnL hkg
    (fun e he => ⟨(hlab e (by rw [eL]; exact he)).1, (hlab e (by rw [eL]; exact he)).2,
      (hed e (by rw [eL]; exact he)).1, (hed e (by rw [eL]; exact he)).2⟩)
    hok E2 G2U c2 hcb Mh Mt Dht PBP PBo fH fT SPL hhl htl hhn htn hgb hgbU hgbc hgbre
    (HG.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)) fq'.2.2.2
    Rq' Rp fq'.1 fp fq'.2.1 cpE fq'.2.2.1 (Sp.clean (L := nexh.laz) cLh h4) hc hM hu d0 hfix
    (fun _ _ _ x y r hn hr => Or.inr ⟨C x y, hr, hnot x y hn⟩)
    (fun _ _ x y hn => ⟨_, rfl, Or.inr ⟨C x y, rfl, hnot x y hn⟩⟩)
    (fun c hc σ Inv ν O n gul hS hF st' regs t tm x y n' r _ hI htr fx fy hx hy hr => by
      subst hr
      exact goalSemC_of_goalSem hI htr _ (some (C x y)) (hblk c hc σ O st' regs t gul x y fx fy hx hy))
    (fun c hc σ Inv ν O gul hS hB st' regs t tm x y hI htr fx fy hx hy res _ =>
      ⟨_, rfl, goalSemC_of_goalSem hI htr _ (some (C x y)) (hblk c hc σ O st' regs t gul x y fx fy hx hy)⟩)
  refine ⟨⟨_, R⟩, fun hm => ?_, hth, fR, cR⟩
  obtain ⟨e', he', ee⟩ := List.mem_map.mp hm
  have := lR e' he'
  have hthe : (pairRes n r nexq'.laz.bond nexp.laz.bond).th = n.th := rfl
  rw [hthe, eth] at ee
  simp only [jmp0] at ee
  omega

/-- `lokS_consF` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_consFMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {fh ft : Noun}
    (hfh : ∃ x y, fh = C x y)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fh) ∨ hinted Md.env.cod p = some true)
    (Kq : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex q region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P ft) ∨ hinted Md.env.cod q = some true)
    (Jq : hinted Md.env.cod q = some true → JNewLSFR (S := S) (Map := Map) Md.run q)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fh p) (Sq : LOKSFR (S := S) (Map := Map) lib N Md.run P ft q) :
    LOKSFR (S := S) (Map := Map) lib N Md.run P (C fh ft) (Nomm.cons p q) := by
  refine ⟨fun {sup L th region g0 g1 nex} hc hr => ?_, fun hF hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed
    hfl hcs hce hr => (fun ⟨a, b, c, d, e⟩ => ⟨a, b, Or.inr c, d, e⟩)
      (lokS_cons_runFMd lib Md hfh Kp Kq Jq Sp Sq hF hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl
        hlab hnd hed hfl hcs hce hr)⟩
  have e : (Md.run sup (Nomm.cons p q) (CGoalL.next L th) region : CM Map (NextL S)) = (do
        let (hed, tel, o) ← splitL ⟨L, th⟩
        let nexh ← pastL Md.env.cod ⟨hed, jmp0 o⟩ q region
        let nex2 ← Md.run sup q (CGoalL.next tel nexh.th) region
        let nex2 ← pastL Md.env.cod nex2 p region
        let nex1 ← Md.run sup p (CGoalL.next nexh.laz nex2.th) region
        copyL nex1 nex2.laz) := (Md.cons _ _ _ _ _).trans rfl
  rw [e] at hr
  obtain ⟨⟨hed, tel, o⟩, g'', hs, hr⟩ := bind_some hr
  simp only at hr
  obtain ⟨nexh, gb, hph, hr⟩ := bind_some hr
  obtain ⟨nexq, g1', h3, hr⟩ := bind_some hr
  obtain ⟨nexq', g1'', hp2, hr⟩ := bind_some hr
  obtain ⟨nexp, g2, h4, hcp⟩ := bind_some hr
  unfold splitL at hs
  obtain ⟨o', g5, h5, hs⟩ := bind_some hs
  obtain ⟨⟨hd', tl'⟩, g6, h6, hs⟩ := bind_some hs
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hs
  have CS := clean_splitLoop h6 hc
  -- the head's goal: `hed` or the bunt of `+past`
  have ch : Clean nexh.laz.sure.ned := by
    rcases Kq with ⟨qp, -⟩ | hq
    · rw [(qp _), pure_apply] at hph
      simp only [Option.some.injEq, Prod.mk.injEq] at hph
      rw [← hph.1]; exact CS.1
    · rcases pastL_hinted hq hph with ⟨x1, -⟩ | ⟨x1, -⟩
      · rw [x1]; exact CS.1
      · rw [x1]; trivial
  have cq := Sq.clean CS.2 h3
  have cq' : Clean nexq'.laz.sure.ned := by
    rcases Kp with ⟨pp, -⟩ | hp
    · rw [(pp _), pure_apply] at hp2
      simp only [Option.some.injEq, Prod.mk.injEq] at hp2
      rw [← hp2.1]; exact cq
    · rcases pastL_hinted hp hp2 with ⟨x1, -⟩ | ⟨x1, -⟩
      · rw [x1]; exact cq
      · rw [x1]; trivial
  have cp := Sp.clean ch h4
  unfold copyL at hcp
  obtain ⟨oc, g7, h7, hcp⟩ := bind_some hcp
  obtain ⟨laz, g8, h8, hcp⟩ := bind_some hcp
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hcp
  obtain ⟨rfl, rfl⟩ := hcp
  exact clean_copyLazyL h8 cp cq'

/-- `jNewLSF_cons` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem jNewLSF_consMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {fh ft : Noun}
    (hfh : ∃ x y, fh = C x y)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fh) ∨ hinted Md.env.cod p = some true)
    (Kq : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex q region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P ft) ∨ hinted Md.env.cod q = some true)
    (Jq : hinted Md.env.cod q = some true → JNewLSFR (S := S) (Map := Map) Md.run q)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fh p) (Sq : LOKSFR (S := S) (Map := Map) lib N Md.run P ft q) :
    JNewLSFR (S := S) (Map := Map) Md.run (Nomm.cons p q) :=
  fun hF hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (lokS_cons_runFMd lib Md hfh Kp Kq Jq Sp Sq hF hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs
      hce hr).2.2.1

/-- `lokS_indirect_runF` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_indirect_runFMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {f fb fc : Noun}
    (M : MinkC2 lib P f fb fc) (hfb : ∃ a b, fb = C a b)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fb) ∨ hinted Md.env.cod p = some true)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) (Sq : LOKSFR (S := S) (Map := Map) lib N Md.run P fc q)
    {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hcount : sixCount (Nomm.n2 p q Option.none) ≤ 255) (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0)
    (hcl0 : Clear g0) (hcb : CondBelow g0) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo) (hta : th.args = [])
    (ht : th.there ∉ (entries L).map Prod.fst) (hsd : Distinct L.sure.ned)
    (hsl : ∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩)
    (hnd : ((entries L).map Prod.fst).Nodup)
    (hed : ∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hfl : Flat L) (hcs : Clean L.sure.ned) (hce : ∀ e ∈ entries L, Clean e.2.sure.ned)
    (hr : Md.run sup (Nomm.n2 p q Option.none) (CGoalL.next L th) region g0 = some (nex, g1)) :
    (∃ Q, RunOKLS (Map := Map) lib N P f L th Q false g0 g1 nex) ∧
      nex.th.there ∉ (entries nex.laz).map Prod.fst ∧ g0.bo ≤ nex.th.there ∧ Flat nex.laz ∧
      (∀ e ∈ entries nex.laz, Clean e.2.sure.ned) := by
  obtain ⟨nex0, g1', out, pro, g2, o, g3, nexF, g4, nexF', g5, nexS, g6, k1, k2, k3, k4, k5, k6, k7⟩ :=
    runMd_n2_none hr
  simp only [simpleNextL, pure_apply, Option.some.injEq, Prod.mk.injEq] at k1
  obtain ⟨rfl, rfl⟩ := k1
  have hlab' : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B fin, HoonMap.get g0.blocks e.1 = some ⟨[], B, fin⟩ :=
    fun e he => ⟨(hlab e he).1, by obtain ⟨_, B, th', hb⟩ := hlab e he; exact ⟨B, _, hb⟩⟩
  have hk2 := k2
  obtain ⟨rfl, rfl, b2, dr2, l2, PF, G2, -, -, -, c0, -⟩ := kerf_specL k2 d0 hcb hu h1 h2 hlab' hnd
  have d2 : g2.drop = false := dr2.trans d0
  have u2 : UpBelow g2 := G2.up hu
  have cl2 : Clear g2 := hcl0.growU G2
  have cb2 : CondBelow g2 := PF.1.below hcb
  have hc : sixCount p ≤ 255 ∧ sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
  -- the `%nok` block (as `indirectC_inner`)
  rw [emit_apply] at k3
  simp only [Option.some.injEq, Prod.mk.injEq] at k3
  obtain ⟨rfl, rfl⟩ := k3
  have nk : ∀ x, g2.re ≤ x → HoonMap.get g2.cond x = Option.none := fun x hx => condBelow_none cb2 hx
  have eb3 : ∀ k, HoonMap.get ({ { g2 with re := g2.re + 1 } with re := g2.re + 1 + 1 }.emitted
      ⟨[], [Pole.nok g2.re (g2.re + 1) g0.re], Termin.hop (jmp0 g0.bo)⟩).blocks k =
      if k = g2.bo then some ⟨[], [Pole.nok g2.re (g2.re + 1) g0.re], Termin.hop (jmp0 g0.bo)⟩ else
        HoonMap.get g2.blocks k := fun k => by
    simp only [Gen.emitted, d2, Bool.false_eq_true, ↓reduceIte, HoonMap.get_put]
  have G0 := growU_emit (g := { { g2 with re := g2.re + 1 } with re := g2.re + 1 + 1 })
    (b := ⟨[], [Pole.nok g2.re (g2.re + 1) g0.re], Termin.hop (jmp0 g0.bo)⟩)
    (fun j hj => by
      simp only [finJumps, List.mem_singleton] at hj; subst hj; simp only [jmp0]; exact ⟨b0, (by omega)⟩) u2
  have G3 : GrowU g2 ({ { g2 with re := g2.re + 1 } with re := g2.re + 1 + 1 }.emitted
      ⟨[], [Pole.nok g2.re (g2.re + 1) g0.re], Termin.hop (jmp0 g0.bo)⟩) := ⟨G0.bo, G0.drop, G0.keep, G0.new⟩
  generalize hg3 : ({ { g2 with re := g2.re + 1 } with re := g2.re + 1 + 1 }.emitted
      ⟨[], [Pole.nok g2.re (g2.re + 1) g0.re], Termin.hop (jmp0 g0.bo)⟩ : Gen Map) = g3 at G3 eb3 k4
  have r3 : g3.re = g2.re + 2 := by rw [← hg3]; simp [Gen.emitted]
  have b3 : g3.bo = g2.bo + 1 := by rw [← hg3]; simp [Gen.emitted]
  have d3 : g3.drop = false := by rw [← hg3]; simp [Gen.emitted, d2]
  have cn3 : g3.cond = g2.cond := by rw [← hg3]; simp [Gen.emitted]
  have k3o : HoonMap.get g3.blocks g2.bo = some ⟨[], [Pole.nok g2.re (g2.re + 1) g0.re], Termin.hop (jmp0 g0.bo)⟩ := by
    rw [eb3, if_pos rfl]
  have E3 : Ext g2 g3 := ⟨by omega, by omega, by rw [d3, d2], fun k hk => by rw [eb3, if_neg (by omega)]⟩
  have u3 : UpBelow g3 := G3.up u2
  have cl3 : Clear g3 := cl2.growU G3
  have cb3 : CondBelow g3 := fun k hk => by rw [cn3] at hk; have := cb2 k hk; omega
  have e3 : ∀ (r : Nat), entries (ofSure (lazyReg r : Sure S)) = [] := fun r => entries_ofSure _
  -- the formula part `q`
  obtain ⟨⟨Qt, Rq⟩, -, -, fq, cqE⟩ := Sq.run (sup := sup) (region := region)
    (L := ofSure (lazyReg (g2.re + 1))) (th := jmp0 g2.bo) (Or.inr (entries_ofSure _)) hc.2 (by omega) d3 u3 cl3 cb3
    (by simp only [jmp0]; omega) (by simp only [jmp0]; omega) rfl (by rw [e3]; simp) trivial
    (fun x hx => by
      simp only [ofSure, sure_mk, lazyReg, NMem] at hx; subst hx
      exact ⟨by omega, by rw [cn3]; exact nk _ (by omega)⟩)
    (fun e he => by rw [e3] at he; cases he) (by rw [e3]; simp) (fun e he => by rw [e3] at he; cases he)
    (flat_ofSure _) trivial (fun e he => by rw [e3] at he; cases he) k4
  -- its `+past` behind `p`
  have tcase : (nexF' = nexF ∧ g5 = g4 ∧ ((∀ s, FitsS nexF.laz.sure s) ∨ TotalC lib P fb)) ∨
      (nexF' = ⟨Lazy.mk Sure.bunt [] ((g4.bo, Lazy.mk nexF.laz.sure nexF.laz.fork []) :: nexF.laz.bond),
          jmp0 g4.bo⟩ ∧
        g5 = (g4.emitted ⟨[], [], Termin.hop nexF.th⟩).tagged g4.bo region) := by
    rcases Kp with ⟨pp, Mp⟩ | hp
    · rw [(pp _), pure_apply] at k5
      simp only [Option.some.injEq, Prod.mk.injEq] at k5
      exact Or.inl ⟨k5.1.symm, k5.2.symm, Or.inr (Mp)⟩
    · rcases pastL_hinted hp k5 with ⟨x1, x2, en, es, _⟩ | ⟨x1, x2⟩
      · exact Or.inl ⟨x1, x2, Or.inl (fun x => fitsS_trivial en es x)⟩
      · exact Or.inr ⟨x1, x2⟩
  have Rq' : RunOKLS (Map := Map) lib N P fc (ofSure (lazyReg (g2.re + 1))) (jmp0 g2.bo) Qt false g3 g5 nexF' := by
    rcases tcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩
    · exact Rq
    · exact Rq.past (fun r hr => by simp only [ofSure, sure_mk, lazyReg, NMem] at hr; subst hr; omega)
        (fun e he => by rw [e3] at he; cases he) rfl (Rq.drop.trans d3) (Rq.grow.up u3) region
  have fq' : Flat nexF'.laz ∧ (∀ e ∈ entries nexF'.laz, Clean e.2.sure.ned) ∧ Clean nexF'.laz.sure.ned ∧
      ((∀ s, FitsS nexF'.laz.sure s) ∨ TotalC lib P fb) := by
    rcases tcase with ⟨rfl, rfl, hf⟩ | ⟨rfl, rfl⟩
    · exact ⟨fq, cqE, Sq.clean (L := ofSure (lazyReg (g2.re + 1))) trivial k4, hf⟩
    · have fl : Flat (Lazy.mk (Sure.bunt : Sure S) [] ((g4.bo, Lazy.mk nexF.laz.sure nexF.laz.fork []) ::
          nexF.laz.bond)) := flat_mk (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · show Lazy.mk nexF.laz.sure nexF.laz.fork [] = ofSure nexF.laz.sure
          rw [fq.1]; rfl
        · exact fq.2 e he)
      refine ⟨fl, fun e he => ?_, trivial, Or.inl (fun s => fitsS_bunt s)⟩
      rw [entries_flat fl] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Sq.clean (L := ofSure (lazyReg (g2.re + 1))) trivial k4
      · exact cqE e (by rw [entries_flat fq]; exact he)
  have d5 : g5.drop = false := Rq'.drop.trans d3
  have u5 : UpBelow g5 := Rq'.grow.up u3
  have cl5 : Clear g5 := cl3.growU Rq'.grow
  have cb5 : CondBelow g5 := Rq'.cfr.below cb3
  have r5 := Rq'.re
  have bo5 := Rq'.bo
  -- the subject part `p`
  obtain ⟨⟨Qh, Rp⟩, -, -, fp, cpE⟩ := Sp.run (sup := sup) (region := region)
    (L := ofSure (lazyReg g2.re)) (th := nexF'.th) (Or.inr (entries_ofSure _)) hc.1 (by omega) d5 u5 cl5 cb5 Rq'.lo Rq'.hi
    (nextArgs_nil Rq'.ent rfl) (by rw [e3]; simp) trivial
    (fun x hx => by
      simp only [ofSure, sure_mk, lazyReg, NMem] at hx; subst hx
      exact ⟨by omega, by rw [Rq'.cfr.get_lt (by omega), cn3]; exact nk _ (Nat.le_refl _)⟩)
    (fun e he => by rw [e3] at he; cases he) (by rw [e3]; simp) (fun e he => by rw [e3] at he; cases he)
    (flat_ofSure _) trivial (fun e he => by rw [e3] at he; cases he) k6
  -- the copy and the pair
  obtain ⟨n, g3', r, hcp, hM, rfl⟩ := copyL_flat' fp fq'.1 k7
  have nfit : ∀ (x y : Noun), ¬ (¬ FitsS (ofSure (lazyReg g2.re : Sure S)).sure x ∨
      ¬ FitsS (ofSure (lazyReg (g2.re + 1) : Sure S)).sure y) :=
    fun x y h => h.elim (fun h => h (fitsS_lazyReg _ x)) (fun h => h (fitsS_lazyReg _ y))
  have hrg : ∀ x, NMem (ofSure (pairReg g2.re : Sure S)).sure.ned x → x = g2.re ∨ x = g2.re + 1 := fun x hx => by
    simpa only [ofSure, sure_mk, pairReg, NMem] using hx
  obtain ⟨R, hth, eth, fR, cR, lR⟩ := pairLS_ok (Fin := fun _ _ _ x y r => r = Tone.zero (C x y))
    (FinB := fun _ _ x y r => r = Tone.zero (C x y)) (L := ofSure (pairReg g2.re)) (th := jmp0 g2.bo)
    (hed := ofSure (lazyReg g2.re)) (tel := ofSure (lazyReg (g2.re + 1))) (o := g2.bo) (PB := fun _ => [])
    (fun _ hm => minkF_consG hfb hm) (fun _ hh => mink_consG_bwd (ft := fc) hfb hh)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (flat_ofSure _) (by simp [ofSure])
    (fun x hx => by rcases hrg x hx with rfl | rfl <;> (rw [cn3]; exact nk _ (by omega)))
    (fun e he => by simp [ofSure] at he)
    ⟨⟨trivial, trivial, fun x a b => by simp only [NMem] at a b; omega⟩,
      fun x hx => by rcases hrg x hx with rfl | rfl <;> omega⟩
    (Ext.refl g3) (GrowU.refl g3) rfl cb3
    (fun r hr => by simp only [ofSure, sure_mk, lazyReg, NMem] at hr; subst hr; exact Or.inl (Or.inl rfl))
    (fun r hr => by simp only [ofSure, sure_mk, lazyReg, NMem] at hr; subst hr; exact Or.inl (Or.inr rfl))
    (fun r a b => by simp only [ofSure, sure_mk, lazyReg, NMem] at a b; omega)
    (Pref.refl g3) (fun _ _ => rfl) (flat_ofSure _) (flat_ofSure _) (fun e he => by simp [ofSure] at he)
    (fun e he => by simp [ofSure] at he) (fun e he => by simp [ofSure] at he) (by simp [ofSure]) (by simp [ofSure])
    (Ext.refl g3) (GrowU.refl g3) rfl rfl
    (Or.inl ⟨rfl, rfl, Or.inl (fun x => fitsS_lazyReg _ x)⟩) fq'.2.2.2
    Rq' Rp fq'.1 fp fq'.2.1 cpE fq'.2.2.1 (Sp.clean (L := ofSure (lazyReg g2.re)) trivial k6) hcp hM u3 d3
    (fun cf _ k h0 h1' => absurd h1' (by omega))
    (fun _ _ _ x y r hn hr => absurd hn (nfit x y)) (fun _ _ x y hn => absurd hn (nfit x y))
    (fun c hc σ Inv ν O n gul hS hF st' regs t tm x y n' r _ hI htr fx fy hx hy hr => by
      subst hr
      exact ⟨fun _ => ⟨st', regs, hI, Needs.le_refl _, ⟨hx, hy⟩, fun _ _ => rfl, rfl⟩,
        fun nf => absurd (fitsS_pairReg _ x y) nf⟩)
    (fun c hc σ Inv ν O gul hS hB st' regs t tm x y hI htr fx fy hx hy res _ =>
      ⟨_, rfl, ⟨fun _ => ⟨st', regs, hI, Needs.le_refl _, ⟨hx, hy⟩, fun _ _ => rfl, rfl⟩,
        fun nf => absurd (fitsS_pairReg _ x y) nf⟩⟩)
  -- the `%nok` block and `+kerf`
  have KL := kerfLB hk2 d0 hcb hu hta h1 h2 hsd hsl hlab' hnd hed
    (nokLB M hfb (by omega) c0 cb2 r3 b3 cn3 E3 G3 k3o R.toRunOKLB)
  refine ⟨⟨_, KL⟩, fun hm => ?_, ?_, fR, cR⟩
  · obtain ⟨e', he', ee⟩ := List.mem_map.mp hm
    have := lR e' he'
    have hthe : (pairRes n r nexF'.laz.bond nexS.laz.bond).th = n.th := rfl
    rw [hthe, eth] at ee
    simp only [jmp0] at ee
    omega
  · show g0.bo ≤ n.th.there
    omega

/-- `lokS_indirectF` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_indirectFMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {f fb fc : Noun}
    (M : MinkC2 lib P f fb fc) (hfb : ∃ a b, fb = C a b)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fb) ∨ hinted Md.env.cod p = some true)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) (Sq : LOKSFR (S := S) (Map := Map) lib N Md.run P fc q) :
    LOKSR (S := S) (Map := Map) false lib N Md.run P f (Nomm.n2 p q Option.none) := by
  refine ⟨fun {sup L th region g0 g1 nex} hc hr => ?_, fun hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed
    hfl hcs hce hr => ?_⟩
  · obtain ⟨nex0, g1', out, pro, g2, o, g3, nexF, g4, nexF', g5, nexS, g6, k1, k2, k3, k4, k5, k6, k7⟩ :=
      runMd_n2_none hr
    have cq := Sq.clean (L := ofSure (lazyReg (g2.re + 1))) trivial k4
    have cq' : Clean nexF'.laz.sure.ned := by
      rcases Kp with ⟨pp, _⟩ | hh
      · rw [(pp _), pure_apply] at k5
        simp only [Option.some.injEq, Prod.mk.injEq] at k5
        obtain ⟨rfl, rfl⟩ := k5
        exact cq
      · rcases pastL_hinted hh k5 with ⟨x1, x2, _⟩ | ⟨x1, x2⟩
        · subst x1 x2; exact cq
        · subst x1 x2; trivial
    exact clean_copyL k7 (Sp.clean (L := ofSure (lazyReg g2.re)) trivial k6) cq'
  · obtain ⟨A, B, C', D, E⟩ := lokS_indirect_runFMd lib Md M hfb Kp Sp Sq hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl
      hlab hnd hed hfl hcs hce hr
    exact ⟨A, B, Or.inr C', D, E⟩

/-- `jNewLS_indirectF` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem jNewLS_indirectFMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {f fb fc : Noun}
    (M : MinkC2 lib P f fb fc) (hfb : ∃ a b, fb = C a b)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fb) ∨ hinted Md.env.cod p = some true)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) (Sq : LOKSFR (S := S) (Map := Map) lib N Md.run P fc q) :
    JNewLSR (S := S) (Map := Map) Md.run (Nomm.n2 p q Option.none) :=
  fun hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (lokS_indirect_runFMd lib Md M hfb Kp Sp Sq hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs
      hce hr).2.2.1

/-- `lokS_sevenF` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_sevenFMd {lib : Lib} {N : Needs} {Md : LCMod S Map} {P : Noun → Prop} {fb fc : Noun} {p q : Nomm}
    (Lq : LOKSFR (S := S) (Map := Map) lib N Md.run (Img lib P fb) fc q)
    (Lp : LOKSR (S := S) (Map := Map) false lib N Md.run P fb p) :
    LOKSFR (S := S) (Map := Map) lib N Md.run P (n3 (A 7) fb fc) (Nomm.n7 p q) := by
  refine ⟨fun {sup L th region g0 g1 nex} hc hr => ?_, fun {sup L th region g0 g2 nex} hF hcount b0 d0 hu hcl hcb
    h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr => ?_⟩
  · rw [runMd_n7] at hr
    obtain ⟨nx, ga, e1, e2⟩ := bind_some hr
    exact Lp.clean (Lq.clean hc e1) e2
  · rw [runMd_n7] at hr
    obtain ⟨nx, g1, hq, hp⟩ := bind_some hr
    have cq : sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
    have cp : sixCount p ≤ 255 := by simp only [sixCount] at hcount; omega
    obtain ⟨⟨Qq, Rq⟩, qne, qj, qfl, qec⟩ :=
      Lq.run hF cq b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hq
    have qc := Lq.clean hcl' hq
    have hargs : nx.th.args = [] := by
      rcases Rq.ent with ⟨_, _, _, ha⟩ | e
      · exact ha
      · simp only [GoalJ] at e; rw [e]; exact hta
    have q1 := Rq.re
    have q2 := Rq.bo
    obtain ⟨⟨Qp, Rp⟩, pne, pj, pfl, pec⟩ := Lp.run (sup := sup) (L := nx.laz) (th := nx.th) (region := region) cp
      (by omega) (Rq.drop.trans d0) (Rq.grow.up hu) (Clear.growU hcl Rq.grow) (Rq.cfr.below hcb)
      Rq.lo Rq.hi hargs qne Rq.dist
      (fun x hx => ⟨by
        rcases Rq.regs x hx with h | h
        · have := (hsl x h).1; omega
        · exact h.2, Rq.ncond x hx⟩)
      (fun e he => ⟨by
        rcases (Rq.labs e he).1 with h | h
        · obtain ⟨e0, he0, e1⟩ := List.mem_map.mp h
          have := (hlab e0 he0).1; rw [e1] at this; omega
        · exact h.2, (Rq.labs e he).2⟩) Rq.nodup
      (fun e he => ⟨(Rq.eregs e he).1, fun x hx => ⟨by
        rcases (Rq.eregs e he).2 x hx with ⟨e0, he0, h⟩ | h | h
        · have := ((hed e0 he0).2 x h).1; omega
        · have := (hsl x h).1; omega
        · exact h.2, Rq.econd e he x hx⟩⟩) qfl qc qec hp
    refine ⟨⟨_, runOKLS_seven Rq Rp (fun r hr => (hsl r hr).1) (fun e he => (hlab e he).1)
      (fun e he r hr => hr.elim)⟩, pne, ?_, pfl, pec⟩
    rcases pj with e | e
    · rw [e]; exact qj
    · exact Or.inr (by have := Rp.bo; omega)

/-- `jNewLSF_seven` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem jNewLSF_sevenMd {lib : Lib} {N : Needs} {Md : LCMod S Map} {P : Noun → Prop} {fb fc : Noun} {p q : Nomm}
    (Lq : LOKSFR (S := S) (Map := Map) lib N Md.run (Img lib P fb) fc q)
    (Lp : LOKSR (S := S) (Map := Map) false lib N Md.run P fb p)
    (Jq : hinted Md.env.cod q = some true → JNewLSFR (S := S) (Map := Map) Md.run q)
    (Jp : hinted Md.env.cod p = some true → JNewLSR (S := S) (Map := Map) Md.run p)
    (hh : hinted Md.env.cod (Nomm.n7 p q) = some true) : JNewLSFR (S := S) (Map := Map) Md.run (Nomm.n7 p q) := by
  intro sup L th region g0 g2 nex hF hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr
  rw [runMd_n7] at hr
  obtain ⟨nx, g1, hq, hp⟩ := bind_some hr
  have cq : sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
  have cp : sixCount p ≤ 255 := by simp only [sixCount] at hcount; omega
  obtain ⟨⟨Qq, Rq⟩, qne, qj, qfl, qec⟩ :=
    Lq.run hF cq b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hq
  have qc := Lq.clean hcl' hq
  have hargs : nx.th.args = [] := by
    rcases Rq.ent with ⟨_, _, _, ha⟩ | e
    · exact ha
    · simp only [GoalJ] at e; rw [e]; exact hta
  have q1 := Rq.re
  have q2 := Rq.bo
  have A1 : ∀ x, NMem nx.laz.sure.ned x → x < g1.re ∧ HoonMap.get g1.cond x = Option.none := fun x hx => ⟨by
      rcases Rq.regs x hx with h | h
      · have := (hsl x h).1; omega
      · exact h.2, Rq.ncond x hx⟩
  have A2 : ∀ e ∈ entries nx.laz, e.1 < g1.bo ∧ ∃ B th', HoonMap.get g1.blocks e.1 = some ⟨[], B, Termin.hop th'⟩ :=
    fun e he => ⟨by
      rcases (Rq.labs e he).1 with h | h
      · obtain ⟨e0, he0, e1⟩ := List.mem_map.mp h
        have := (hlab e0 he0).1; rw [e1] at this; omega
      · exact h.2, (Rq.labs e he).2⟩
  have A3 : ∀ e ∈ entries nx.laz, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g1.re ∧ HoonMap.get g1.cond x = Option.none := fun e he =>
    ⟨(Rq.eregs e he).1, fun x hx => ⟨by
      rcases (Rq.eregs e he).2 x hx with ⟨e0, he0, h⟩ | h | h
      · have := ((hed e0 he0).2 x h).1; omega
      · have := (hsl x h).1; omega
      · exact h.2, Rq.econd e he x hx⟩⟩
  have pj := (Lp.run (sup := sup) (L := nx.laz) (th := nx.th) (region := region) cp
    (by omega) (Rq.drop.trans d0) (Rq.grow.up hu) (Clear.growU hcl Rq.grow) (Rq.cfr.below hcb)
    Rq.lo Rq.hi hargs qne Rq.dist A1 A2 Rq.nodup A3 qfl qc qec hp).2.2.1
  by_cases hq' : hinted Md.env.cod q = some true
  · have jq := Jq hq' hF cq b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hq
    rcases pj with e | e
    · rw [e]; exact jq
    · omega
  · have hp' : hinted Md.env.cod p = some true := by
      simp only [hinted] at hh
      cases e : hinted Md.env.cod p with
      | none => rw [e] at hh; cases hh
      | some b => cases b with
        | true => rfl
        | false => rw [e] at hh; exact absurd hh hq'
    have jp := Jp hp' (sup := sup) (L := nx.laz) (th := nx.th) (region := region) cp
      (by omega) (Rq.drop.trans d0) (Rq.grow.up hu) (Clear.growU hcl Rq.grow) (Rq.cfr.below hcb)
      Rq.lo Rq.hi hargs qne Rq.dist A1 A2 Rq.nodup A3 qfl qc qec hp
    omega

/-- `runLC_n3_next` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem runMd_n3_next (Md : LCMod S Map) (sup : Option Nomm) (p : Nomm) (L : Lazy S) (th : Jmp)
    (region : List Nat) :
    (Md.run sup (Nomm.n3 p) (CGoalL.next L th) region : CM Map (NextL S)) =
      if noneEquivalentL L then Md.run sup p (CGoalL.next L th) region else (do
        let a ← collapseLazyAtomL ⟨L, th⟩
        match a with
        | Option.none => fun _ => Option.none
        | some (r, o) => do
            let (z, o') ← forl r o
            let r' ← re
            let oc ← emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩
            Md.run sup p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region) := by
  exact (Md.n3 _ _ _ _).trans rfl

/-- `three_pre` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem three_preMd {Md : LCMod S Map} {sup : Option Nomm} {p : Nomm} {L : Lazy S} {th : Jmp} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} (d0 : g0.drop = false) (hcb : CondBelow g0)
    (hnr : ∀ x, NMem L.sure.ned x → x < g0.re) (hnc : ∀ x, NMem L.sure.ned x → HoonMap.get g0.cond x = Option.none)
    (hn : (th.there :: (entries L).map Prod.fst).Nodup)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B fin, HoonMap.get g0.blocks e.1 = some ⟨[], B, fin⟩)
    (hen : ∀ e ∈ entries L, NB g0.re e.2.sure.ned) (b0 : 1 ≤ g0.bo) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo)
    (en : ¬ noneEquivalentL L = true)
    (hr : Md.run sup (Nomm.n3 p) (CGoalL.next L th) region g0 = some (nex, g1)) :
    ∃ (r o : Nat) (gA : Gen Map) (z o' : Nat) (g3 gE : Gen Map),
      collapseLazyAtomL ⟨L, th⟩ g0 = some (some (r, o), gA) ∧
      (forl r o : CM Map (Nat × Nat)) gA = some ((z, o'), g3) ∧
      gE = ({ g3 with re := g3.re + 1 } : Gen Map).emitted ⟨[], [], Termin.clq g3.re (jmp0 z) (jmp0 o')⟩ ∧
      CollPre L th g0 gA r o ∧ (1 ≤ o ∧ o < gA.bo) ∧ g3.cond = gA.cond ∧ gA.drop = false ∧
      gE.re = g3.re + 1 ∧ gE.bo = g3.bo + 1 ∧ gE.cond = g3.cond ∧ gE.drop = false ∧ Ext g3 gE ∧ Grow gA gE ∧
      HoonMap.get gE.blocks g3.bo = some ⟨[], [], Termin.clq g3.re (jmp0 z) (jmp0 o')⟩ ∧
      Md.run sup p (CGoalL.next (ofSure (lazyReg g3.re)) (jmp0 g3.bo)) region gE = some (nex, g1) := by
  rw [runMd_n3_next, if_neg en] at hr
  obtain ⟨a, gA, hc2, h⟩ := bind_some hr
  rcases a with _ | ⟨r, o⟩
  · cases h
  have CP := collapsePre_spec (r := r) (there := o) hc2 rfl d0 hcb hnr hnc (List.nodup_cons.mp hn).2 hlab hen
  obtain ⟨⟨z, o'⟩, g3, h3, h⟩ := bind_some h
  have c1 := CP.le
  have c2 := CP.bo1
  have hth' : 1 ≤ o ∧ o < gA.bo := by
    rcases CP.shape with ⟨e, eb, -⟩ | ⟨e, eb, -⟩ <;> (rw [e]; omega)
  obtain ⟨E23, r3, b3, -⟩ := forl_ok h3 CP.rlt
  have Fd := forl_down h3 hth'.1 hth'.2 (by omega)
  have c3 : g3.cond = gA.cond := (kc_forl r o).keep gA _ g3 h3
  have d2 : gA.drop = false := CP.drop.trans d0
  have d3 : g3.drop = false := E23.2.2.1.trans d2
  simp only [bind_apply, re_apply, emit_apply, Option.bind_some] at h
  obtain ⟨g4, hg4⟩ : ∃ g4 : Gen Map, g4 = { g3 with re := g3.re + 1 } := ⟨_, rfl⟩
  obtain ⟨blk, hblk⟩ : ∃ blk : Blob, blk = ⟨[], [], Termin.clq g3.re (jmp0 z) (jmp0 o')⟩ := ⟨_, rfl⟩
  obtain ⟨gE, hgE⟩ : ∃ gE : Gen Map, gE = g4.emitted blk := ⟨_, rfl⟩
  have hbo4 : g4.bo = g3.bo := by rw [hg4]
  have hre4 : g4.re = g3.re + 1 := by rw [hg4]
  have hcn4 : g4.cond = g3.cond := by rw [hg4]
  have hdr4 : g4.drop = false := by rw [hg4]; exact d3
  rw [← hg4, ← hblk, ← hgE] at h
  have G3E : Grow g3 gE := by
    have g34 : Grow g3 g4 := by rw [hg4]; exact grow_re g3
    have g4E : Grow g4 gE := by
      rw [hgE]; refine grow_emit ?_
      rw [hblk, hbo4]; exact jumpsBelow_two rfl Fd.2.1 Fd.2.2
    exact g34.trans g4E
  refine ⟨r, o, gA, z, o', g3, gE, hc2, h3, by rw [hgE, hg4, hblk], CP, hth', c3, d2,
    by rw [hgE, emitted_re, hre4], by rw [hgE, emitted_bo, hbo4], by rw [hgE, ← hcn4]; rfl,
    by rw [hgE, emitted_drop]; exact hdr4, by rw [hgE, hg4]; exact (ext_re _).trans (ext_emit _ _),
    Fd.1.trans G3E, by rw [hgE, ← hbo4, emitted_get g4 blk hdr4, hblk], h⟩

/-- `lokS_three_run` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_three_runMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC3 lib P f fb) (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p)
    {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hcount : sixCount (Nomm.n3 p) ≤ 255) (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0)
    (hcl0 : Clear g0) (hcb : CondBelow g0) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo) (hta : th.args = [])
    (ht : th.there ∉ (entries L).map Prod.fst) (hsd : Distinct L.sure.ned)
    (hsl : ∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩)
    (hnd : ((entries L).map Prod.fst).Nodup)
    (hed : ∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hfl : Flat L) (hcs : Clean L.sure.ned) (hce : ∀ e ∈ entries L, Clean e.2.sure.ned)
    (hr : Md.run sup (Nomm.n3 p) (CGoalL.next L th) region g0 = some (nex, g1)) :
    (∃ Q, RunOKLS (Map := Map) lib N P f L th Q true g0 g1 nex) ∧
      nex.th.there ∉ (entries nex.laz).map Prod.fst ∧
      ((nex.th = th ∨ g0.bo ≤ nex.th.there) ∧ (noneEquivalentL L = false → g0.bo ≤ nex.th.there)) ∧
      Flat nex.laz ∧ (∀ e ∈ entries nex.laz, Clean e.2.sure.ned) := by
  have hc : sixCount p ≤ 255 := by simpa only [sixCount] using hcount
  by_cases en : noneEquivalentL L = true
  · rw [runMd_n3_next, if_pos en] at hr
    obtain ⟨⟨Q, R⟩, a, b, c, d⟩ := Sp.run (Or.inl (noneEq_sure en).1) hc b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl
      hlab hnd hed hfl hcs hce hr
    have R' := R.wutNone M en
    have hE : gsE true L = gsE false L := by simp [gsE, (noneEq_sure en).1]
    have F1 := R'.front
    have F2 := R'.fs
    unfold FrontsS at F2
    rw [← hE] at F1 F2
    exact ⟨⟨_, { toRunOKLB := { R'.toRunOKLB with front := F1 }, fs := F2 }⟩, a,
      ⟨b, fun h => by rw [h] at en; cases en⟩, c, d⟩
  obtain ⟨r, o, gA, z, o', g3, gE, -, h3, -, CP, hth', c3, d2, hreE, hboE, hcnE, hdE, E3E, GAE, hbE, h⟩ :=
    three_preMd d0 hcb (fun x hx => (hsl x hx).1) (fun x hx => (hsl x hx).2) (List.nodup_cons.mpr ⟨ht, hnd⟩)
      (fun e he => ⟨(hlab e he).1, by obtain ⟨B, th'', hb⟩ := (hlab e he).2; exact ⟨B, _, hb⟩⟩)
      (fun e he x hx => ((hed e he).2 x hx).1) b0 h1 h2 en hr
  have c1 := CP.le
  have c2 := CP.bo1
  obtain ⟨E23, r3, b3, -⟩ := forl_ok h3 CP.rlt
  have GUA : GrowU g0 gA := CP.grow.toU hu
  have huA : UpBelow gA := GUA.up hu
  have GU : GrowU gA gE := GAE.toU huA
  have cbA : CondBelow gA := CP.pfor.1.below hcb
  have cbE : CondBelow gE := fun x hx => by rw [hcnE, c3] at hx; have := cbA x hx; omega
  have eR : entries (ofSure (lazyReg g3.re : Sure S)) = [] := entries_ofSure _
  obtain ⟨⟨Qp, Rp⟩, pne, pj, pfl, pec⟩ := Sp.run (sup := sup) (L := ofSure (lazyReg g3.re)) (th := jmp0 g3.bo)
    (region := region) (Or.inr eR) hc (by omega) hdE (GU.up huA)
    ((hcl0.growU GUA).growU GU) cbE
    (by simp only [jmp0]; omega) (by simp only [jmp0]; omega) rfl (by rw [eR]; simp) trivial
    (fun x hx => by
      simp only [lazyReg, ofSure, NMem] at hx; subst hx
      exact ⟨by omega, by rw [hcnE, c3]; exact condBelow_none cbA (by omega)⟩)
    (fun e he => by rw [eR] at he; cases he) (by rw [eR]; simp) (fun e he => by rw [eR] at he; cases he)
    (flat_ofSure _) trivial (fun e he => by rw [eR] at he; cases he) h
  have RA := clqLB (Map := Map) M (g2 := gA) (g3 := g3) (gE := gE) CP.rlt CP.rkey cbA d2 h3 c3 hreE hboE hcnE
    E3E GU hth' hbE Rp.toRunOKLB
  have hfr : ∀ e ∈ entries nex.laz, ∀ x, NMem e.2.sure.ned x → gA.re ≤ x := fun e he x hx => by
    rcases (Rp.eregs e he).2 x hx with ⟨e0, h0, _⟩ | h | h
    · rw [eR] at h0; cases h0
    · simp only [ofSure, sure_mk, lazyReg, NMem] at h; omega
    · omega
  have RS := collLS (Map := Map) CP hu (fun e he => (hlab e he).1) (fun x hx => (hsl x hx).1)
    (fun e he x hx => (hed e he).2 x hx) hfr RA
  have J : g0.bo ≤ nex.th.there := by
    rcases pj with e | e
    · rw [e]; simp only [jmp0]; omega
    · omega
  exact ⟨⟨_, RS⟩, pne, ⟨Or.inr J, fun _ => J⟩, pfl, pec⟩

/-- `lokS_three` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_threeMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC3 lib P f fb) (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) :
    LOKSR (S := S) (Map := Map) true lib N Md.run P f (Nomm.n3 p) := by
  refine ⟨fun {sup L th region g0 g1 nex} hc hr => ?_, fun {sup L th region g0 g1 nex} hcount b0 d0 hu hcl hcb
    h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr => ?_⟩
  · rw [runMd_n3_next] at hr
    by_cases en : noneEquivalentL L = true
    · rw [if_pos en] at hr; exact Sp.clean hc hr
    · rw [if_neg en] at hr
      obtain ⟨a, gA, hc2, h⟩ := bind_some hr
      rcases a with _ | ⟨r, o⟩
      · cases h
      obtain ⟨⟨z, o'⟩, g3, h3, h⟩ := bind_some h
      simp only [bind_apply, re_apply, emit_apply, Option.bind_some] at h
      exact Sp.clean (L := ofSure (lazyReg _)) trivial h
  · obtain ⟨H, ne, ⟨j, -⟩, fl, ec⟩ := lokS_three_runMd lib Md M Sp hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl
      hlab hnd hed hfl hcl' hce hr
    exact ⟨H, ne, j, fl, ec⟩

/-- `jNewLS_three` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem jNewLS_threeMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p : Nomm} {P : Noun → Prop} {f fb : Noun}
    (M : MinkC3 lib P f fb) (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p)
    (Jp : hinted Md.env.cod p = some true → JNewLSFR (S := S) (Map := Map) Md.run p)
    (hh : hinted Md.env.cod (Nomm.n3 p) = some true) : JNewLSR (S := S) (Map := Map) Md.run (Nomm.n3 p) := by
  intro sup L th region g0 g1 nex hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr
  by_cases en : noneEquivalentL L = true
  · have hr' := hr
    rw [runMd_n3_next, if_pos en] at hr'
    exact Jp (by simpa only [hinted] using hh) (Or.inl (noneEq_sure en).1) (by simpa only [sixCount] using hcount)
      b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce hr'
  · exact (lokS_three_runMd lib Md M Sp hcount b0 d0 hu hcl hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcl' hce
      hr).2.2.1.2 (by simpa using en)

/-- `pairRun_ok` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem pairRun_okMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {fb fc : Noun}
    (hfb : ∃ a b, fb = C a b)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fb) ∨ hinted Md.env.cod p = some true)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) (Sq : LOKSFR (S := S) (Map := Map) lib N Md.run P fc q)
    {sup : Option Nomm} {region : List Nat} {g3 g4 g5 g6 g' : Gen Map} {nexF nexF' nexS nex : NextL S} {a o : Nat}
    (hc : sixCount p ≤ 255 ∧ sixCount q ≤ 255) (ho1 : 1 ≤ o) (ho : o < g3.bo) (d3 : g3.drop = false)
    (u3 : UpBelow g3) (cl3 : Clear g3) (cb3 : CondBelow g3) (ha : a + 2 ≤ g3.re)
    (hca : HoonMap.get g3.cond a = Option.none) (hca1 : HoonMap.get g3.cond (a + 1) = Option.none)
    (k4 : Md.run sup q (CGoalL.next (ofSure (lazyReg (a + 1))) (jmp0 o)) region g3 = some (nexF, g4))
    (k5 : pastL Md.env.cod nexF p region g4 = some (nexF', g5))
    (k6 : Md.run sup p (CGoalL.next (ofSure (lazyReg a)) nexF'.th) region g5 = some (nexS, g6))
    (k7 : copyL nexS nexF'.laz g6 = some (nex, g')) :
    (∃ Q, RunOKLS (Map := Map) lib N P (C fb fc) (ofSure (pairReg a)) (jmp0 o) Q false g3 g' nex) ∧
      nex.th.there ∉ (entries nex.laz).map Prod.fst ∧ g3.bo ≤ nex.th.there ∧ Flat nex.laz ∧
      (∀ e ∈ entries nex.laz, Clean e.2.sure.ned) := by
  have e3 : ∀ (r : Nat), entries (ofSure (lazyReg r : Sure S)) = [] := fun r => entries_ofSure _
  -- the formula part `q`
  obtain ⟨⟨Qt, Rq⟩, -, -, fq, cqE⟩ := Sq.run (sup := sup) (region := region)
    (L := ofSure (lazyReg (a + 1))) (th := jmp0 o) (Or.inr (entries_ofSure _)) hc.2 (by omega) d3 u3 cl3 cb3
    (by simp only [jmp0]; omega) (by simp only [jmp0]; omega) rfl (by rw [e3]; simp) trivial
    (fun x hx => by
      simp only [ofSure, sure_mk, lazyReg, NMem] at hx; subst hx
      exact ⟨by omega, hca1⟩)
    (fun e he => by rw [e3] at he; cases he) (by rw [e3]; simp) (fun e he => by rw [e3] at he; cases he)
    (flat_ofSure _) trivial (fun e he => by rw [e3] at he; cases he) k4
  -- its `+past` behind `p`
  have tcase : (nexF' = nexF ∧ g5 = g4 ∧ ((∀ s, FitsS nexF.laz.sure s) ∨ TotalC lib P fb)) ∨
      (nexF' = ⟨Lazy.mk Sure.bunt [] ((g4.bo, Lazy.mk nexF.laz.sure nexF.laz.fork []) :: nexF.laz.bond),
          jmp0 g4.bo⟩ ∧
        g5 = (g4.emitted ⟨[], [], Termin.hop nexF.th⟩).tagged g4.bo region) := by
    rcases Kp with ⟨pp, Mp⟩ | hp
    · rw [(pp _), pure_apply] at k5
      simp only [Option.some.injEq, Prod.mk.injEq] at k5
      exact Or.inl ⟨k5.1.symm, k5.2.symm, Or.inr (Mp)⟩
    · rcases pastL_hinted hp k5 with ⟨x1, x2, en, es, _⟩ | ⟨x1, x2⟩
      · exact Or.inl ⟨x1, x2, Or.inl (fun x => fitsS_trivial en es x)⟩
      · exact Or.inr ⟨x1, x2⟩
  have Rq' : RunOKLS (Map := Map) lib N P fc (ofSure (lazyReg (a + 1))) (jmp0 o) Qt false g3 g5 nexF' := by
    rcases tcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩
    · exact Rq
    · exact Rq.past (fun r hr => by simp only [ofSure, sure_mk, lazyReg, NMem] at hr; subst hr; omega)
        (fun e he => by rw [e3] at he; cases he) rfl (Rq.drop.trans d3) (Rq.grow.up u3) region
  have fq' : Flat nexF'.laz ∧ (∀ e ∈ entries nexF'.laz, Clean e.2.sure.ned) ∧ Clean nexF'.laz.sure.ned ∧
      ((∀ s, FitsS nexF'.laz.sure s) ∨ TotalC lib P fb) := by
    rcases tcase with ⟨rfl, rfl, hf⟩ | ⟨rfl, rfl⟩
    · exact ⟨fq, cqE, Sq.clean (L := ofSure (lazyReg (a + 1))) trivial k4, hf⟩
    · have fl : Flat (Lazy.mk (Sure.bunt : Sure S) [] ((g4.bo, Lazy.mk nexF.laz.sure nexF.laz.fork []) ::
          nexF.laz.bond)) := flat_mk (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · show Lazy.mk nexF.laz.sure nexF.laz.fork [] = ofSure nexF.laz.sure
          rw [fq.1]; rfl
        · exact fq.2 e he)
      refine ⟨fl, fun e he => ?_, trivial, Or.inl (fun s => fitsS_bunt s)⟩
      rw [entries_flat fl] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Sq.clean (L := ofSure (lazyReg (a + 1))) trivial k4
      · exact cqE e (by rw [entries_flat fq]; exact he)
  have d5 : g5.drop = false := Rq'.drop.trans d3
  have u5 : UpBelow g5 := Rq'.grow.up u3
  have cl5 : Clear g5 := cl3.growU Rq'.grow
  have cb5 : CondBelow g5 := Rq'.cfr.below cb3
  have r5 := Rq'.re
  have bo5 := Rq'.bo
  -- the subject part `p`
  obtain ⟨⟨Qh, Rp⟩, -, -, fp, cpE⟩ := Sp.run (sup := sup) (region := region)
    (L := ofSure (lazyReg a)) (th := nexF'.th) (Or.inr (entries_ofSure _)) hc.1 (by omega) d5 u5 cl5 cb5 Rq'.lo Rq'.hi
    (nextArgs_nil Rq'.ent rfl) (by rw [e3]; simp) trivial
    (fun x hx => by
      simp only [ofSure, sure_mk, lazyReg, NMem] at hx; subst hx
      exact ⟨by omega, by rw [Rq'.cfr.get_lt (by omega)]; exact hca⟩)
    (fun e he => by rw [e3] at he; cases he) (by rw [e3]; simp) (fun e he => by rw [e3] at he; cases he)
    (flat_ofSure _) trivial (fun e he => by rw [e3] at he; cases he) k6
  -- the copy and the pair
  obtain ⟨n, g3', r, hcp, hM, rfl⟩ := copyL_flat' fp fq'.1 k7
  have nfit : ∀ (x y : Noun), ¬ (¬ FitsS (ofSure (lazyReg a : Sure S)).sure x ∨
      ¬ FitsS (ofSure (lazyReg (a + 1) : Sure S)).sure y) :=
    fun x y h => h.elim (fun h => h (fitsS_lazyReg _ x)) (fun h => h (fitsS_lazyReg _ y))
  have hrg : ∀ x, NMem (ofSure (pairReg a : Sure S)).sure.ned x → x = a ∨ x = a + 1 := fun x hx => by
    simpa only [ofSure, sure_mk, pairReg, NMem] using hx
  obtain ⟨R, hth, eth, fR, cR, lR⟩ := pairLS_ok (Fin := fun _ _ _ x y r => r = Tone.zero (C x y))
    (FinB := fun _ _ x y r => r = Tone.zero (C x y)) (L := ofSure (pairReg a)) (th := jmp0 o)
    (hed := ofSure (lazyReg a)) (tel := ofSure (lazyReg (a + 1))) (o := o) (PB := fun _ => [])
    (fun _ hm => minkF_consG hfb hm) (fun _ hh => mink_consG_bwd (ft := fc) hfb hh)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (flat_ofSure _) (by simp [ofSure])
    (fun x hx => by rcases hrg x hx with rfl | rfl <;> assumption)
    (fun e he => by simp [ofSure] at he)
    ⟨⟨trivial, trivial, fun x h1 h2 => by simp only [NMem] at h1 h2; omega⟩,
      fun x hx => by rcases hrg x hx with rfl | rfl <;> omega⟩
    (Ext.refl g3) (GrowU.refl g3) rfl cb3
    (fun r hr => by simp only [ofSure, sure_mk, lazyReg, NMem] at hr; subst hr; exact Or.inl (Or.inl rfl))
    (fun r hr => by simp only [ofSure, sure_mk, lazyReg, NMem] at hr; subst hr; exact Or.inl (Or.inr rfl))
    (fun r h1 h2 => by simp only [ofSure, sure_mk, lazyReg, NMem] at h1 h2; omega)
    (Pref.refl g3) (fun _ _ => rfl) (flat_ofSure _) (flat_ofSure _) (fun e he => by simp [ofSure] at he)
    (fun e he => by simp [ofSure] at he) (fun e he => by simp [ofSure] at he) (by simp [ofSure]) (by simp [ofSure])
    (Ext.refl g3) (GrowU.refl g3) rfl rfl
    (Or.inl ⟨rfl, rfl, Or.inl (fun x => fitsS_lazyReg _ x)⟩) fq'.2.2.2
    Rq' Rp fq'.1 fp fq'.2.1 cpE fq'.2.2.1 (Sp.clean (L := ofSure (lazyReg a)) trivial k6) hcp hM u3 d3
    (fun cf _ k h0 h1' => absurd h1' (by omega))
    (fun _ _ _ x y r hn hr => absurd hn (nfit x y)) (fun _ _ x y hn => absurd hn (nfit x y))
    (fun c hc σ Inv ν O n gul hS hF st' regs t tm x y n' r _ hI htr fx fy hx hy hr => by
      subst hr
      exact ⟨fun _ => ⟨st', regs, hI, Needs.le_refl _, ⟨hx, hy⟩, fun _ _ => rfl, rfl⟩,
        fun nf => absurd (fitsS_pairReg _ x y) nf⟩)
    (fun c hc σ Inv ν O gul hS hB st' regs t tm x y hI htr fx fy hx hy res _ =>
      ⟨_, rfl, ⟨fun _ => ⟨st', regs, hI, Needs.le_refl _, ⟨hx, hy⟩, fun _ _ => rfl, rfl⟩,
        fun nf => absurd (fitsS_pairReg _ x y) nf⟩⟩)
  refine ⟨⟨_, R⟩, fun hm => ?_, ?_, fR, cR⟩
  · obtain ⟨e', he', ee⟩ := List.mem_map.mp hm
    have := lR e' he'
    have hthe : (pairRes n r nexF'.laz.bond nexS.laz.bond).th = n.th := rfl
    rw [hthe, eth] at ee
    simp only [jmp0] at ee
    omega
  · show g3.bo ≤ n.th.there
    omega

/-- `runLC_n5_next` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem runMd_n5_next (Md : LCMod S Map) (sup : Option Nomm) (p q : Nomm) (L : Lazy S) (th : Jmp)
    (region : List Nat) :
    (Md.run sup (Nomm.n5 p q) (CGoalL.next L th) region : CM Map (NextL S)) = (do
      let rp ← re
      let rq ← re
      let o ← (do
        let a ← collapseLazyAtomL ⟨L, th⟩
        match a with
        | Option.none =>
            if th.args = [] then emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩
            else fun _ => Option.none
        | some (r, o) => do
            let (z, o') ← forl r o
            emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩ : CM Map Nat)
      let nexq ← Md.run sup q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← pastL Md.env.cod nexq p region
      let nexp ← Md.run sup p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyL nexp nexq.laz) := by
  exact (Md.n5 _ _ _ _ _).trans rfl

/-- `runLC_n5_split` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem runMd_n5_split {Md : LCMod S Map} {sup : Option Nomm} {p q : Nomm} {L : Lazy S} {th : Jmp}
    {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hr : Md.run sup (Nomm.n5 p q) (CGoalL.next L th) region g0 = some (nex, g1)) :
    ∃ (o : Nat) (gE : Gen Map) (nexF : NextL S) (g4 : Gen Map) (nexF' : NextL S) (g5 : Gen Map) (nexS : NextL S)
      (g6 : Gen Map),
      (do
        let a ← collapseLazyAtomL ⟨L, th⟩
        match a with
        | Option.none =>
            if th.args = [] then emit ⟨[], [Pole.equ g0.re (g0.re + 1)], Termin.hop (jmp0 th.there)⟩
            else fun _ => Option.none
        | some (r, o) => do
            let (z, o') ← forl r o
            emit ⟨[], [], Termin.eqq g0.re (g0.re + 1) (jmp0 z) (jmp0 o')⟩ : CM Map Nat)
        { { g0 with re := g0.re + 1 } with re := g0.re + 1 + 1 } = some (o, gE) ∧
      Md.run sup q (CGoalL.next (ofSure (lazyReg (g0.re + 1))) (jmp0 o)) region gE = some (nexF, g4) ∧
      pastL Md.env.cod nexF p region g4 = some (nexF', g5) ∧
      Md.run sup p (CGoalL.next (ofSure (lazyReg g0.re)) nexF'.th) region g5 = some (nexS, g6) ∧
      copyL nexS nexF'.laz g6 = some (nex, g1) := by
  rw [runMd_n5_next] at hr
  obtain ⟨rp, gr1, hr1, hr⟩ := bind_some hr
  obtain ⟨rq, gr2, hr2, hr⟩ := bind_some hr
  rw [re_apply] at hr1 hr2
  simp only [Option.some.injEq, Prod.mk.injEq] at hr1 hr2
  obtain ⟨rfl, rfl⟩ := hr1
  obtain ⟨rfl, rfl⟩ := hr2
  obtain ⟨o, gE, hE, h⟩ := bind_some hr
  obtain ⟨nexF, g4, k4, h⟩ := bind_some h
  obtain ⟨nexF', g5, k5, h⟩ := bind_some h
  obtain ⟨nexS, g6, k6, k7⟩ := bind_some h
  exact ⟨o, gE, nexF, g4, nexF', g5, nexS, g6, hE, k4, k5, k6, k7⟩

/-- `lokS_five_run` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_five_runMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {f fb fc : Noun}
    (M : MinkC5 lib P f fb fc) (hfb : ∃ a b, fb = C a b)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fb) ∨ hinted Md.env.cod p = some true)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) (Sq : LOKSFR (S := S) (Map := Map) lib N Md.run P fc q)
    {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hcount : sixCount (Nomm.n5 p q) ≤ 255) (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0)
    (hcl0 : Clear g0) (hcb : CondBelow g0) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo) (hta : th.args = [])
    (ht : th.there ∉ (entries L).map Prod.fst) (hsd : Distinct L.sure.ned)
    (hsl : ∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩)
    (hnd : ((entries L).map Prod.fst).Nodup)
    (hed : ∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hr : Md.run sup (Nomm.n5 p q) (CGoalL.next L th) region g0 = some (nex, g1)) :
    (∃ Q, RunOKLS (Map := Map) lib N P f L th Q true g0 g1 nex) ∧
      nex.th.there ∉ (entries nex.laz).map Prod.fst ∧ g0.bo ≤ nex.th.there ∧ Flat nex.laz ∧
      (∀ e ∈ entries nex.laz, Clean e.2.sure.ned) := by
  have hc : sixCount p ≤ 255 ∧ sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
  obtain ⟨o, gE, nexF, g4, nexF', g5, nexS, g6, hE, k4, k5, k6, k7⟩ := runMd_n5_split hr
  obtain ⟨g0', hg0'⟩ : ∃ g : Gen Map, g = { { g0 with re := g0.re + 1 } with re := g0.re + 1 + 1 } := ⟨_, rfl⟩
  rw [← hg0'] at hE
  have r0' : g0'.re = g0.re + 2 := by rw [hg0']
  have b0' : g0'.bo = g0.bo := by rw [hg0']
  have c0' : g0'.cond = g0.cond := by rw [hg0']
  have d0' : g0'.drop = false := by rw [hg0']; exact d0
  have bl0' : g0'.blocks = g0.blocks := by rw [hg0']
  have cb0' : CondBelow g0' := fun k hk => by rw [c0'] at hk; have := hcb k hk; omega
  have nk0 : ∀ x, g0.re ≤ x → HoonMap.get g0.cond x = Option.none := fun x hx => condBelow_none hcb hx
  obtain ⟨a, gA, hc2, hE⟩ := bind_some hE
  by_cases en : noneEquivalentL L = true
  · -- the goal asks nothing: the block `[equ r-p r-q] hop th`
    rw [collapseL_noneEq hta en, pure_apply] at hc2
    simp only [Option.some.injEq, Prod.mk.injEq] at hc2
    obtain ⟨rfl, rfl⟩ := hc2
    simp only [if_pos hta, emit_apply, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    obtain ⟨blk, hblk⟩ : ∃ blk : Blob, blk = ⟨[], [Pole.equ g0.re (g0.re + 1)], Termin.hop (jmp0 th.there)⟩ :=
      ⟨_, rfl⟩
    rw [← hblk, b0'] at k4
    have reE : (g0'.emitted blk).re = g0.re + 2 := by rw [emitted_re, r0']
    have boE : (g0'.emitted blk).bo = g0.bo + 1 := by rw [emitted_bo, b0']
    have cnE : (g0'.emitted blk).cond = g0.cond := by rw [← c0']; rfl
    have dE : (g0'.emitted blk).drop = false := by rw [emitted_drop]; exact d0'
    have kE : HoonMap.get (g0'.emitted blk).blocks g0.bo = some blk := by rw [← b0']; exact emitted_get g0' blk d0'
    have E0 : Ext g0 g0' := by rw [hg0']; exact (ext_re _).trans (ext_re _)
    have EE : Ext g0 (g0'.emitted blk) := E0.trans (ext_emit _ _)
    have G0 : Grow g0 (g0'.emitted blk) := by
      have g00 : Grow g0 g0' := by rw [hg0']; exact (grow_re _).trans (grow_re _)
      exact g00.trans (grow_emit (by rw [hblk, b0']; exact jumpsBelow_hop (j := jmp0 th.there) h1 h2))
    have GU : GrowU g0 (g0'.emitted blk) := G0.toU hu
    obtain ⟨⟨Qp, Rp⟩, pne, pj, pfl, pec⟩ := pairRun_okMd (a := g0.re) (o := g0.bo) lib Md hfb Kp Sp Sq hc b0
      (by omega) dE (GU.up hu) (hcl0.growU GU) (fun k hk => by rw [cnE] at hk; have := hcb k hk; omega)
      (by omega) (by rw [cnE]; exact nk0 _ (Nat.le_refl _)) (by rw [cnE]; exact nk0 _ (by omega)) k4 k5 k6 k7
    have RS := equLS M hfb en hta (fun e he => (hlab e he).1) hcb reE boE cnE EE GU (by rw [kE, hblk])
      Rp.toRunOKLB
    exact ⟨⟨_, RS⟩, pne, by omega, pfl, pec⟩
  · -- the collapse, `+forl`, the block `[eqq r-p r-q z o']`
    have en' : noneEquivalentL L = false := by simpa using en
    rcases a with _ | ⟨r, o0⟩
    · exact absurd (collapseL_isSome hc2 en') (by simp)
    have CP0 := collapsePre_spec (r := r) (there := o0) hc2 rfl d0' cb0' (fun x hx => by have := (hsl x hx).1; omega)
      (fun x hx => by rw [c0']; exact (hsl x hx).2) hnd
      (fun e he => ⟨by rw [b0']; exact (hlab e he).1, by
        obtain ⟨B, th'', hb⟩ := (hlab e he).2; exact ⟨B, _, by rw [bl0']; exact hb⟩⟩)
      (fun e he x hx => by have := ((hed e he).2 x hx).1; omega)
    have CP : CollPre L th g0 gA r o0 := CollPre.lower (k := g0.re + 1 + 1) (by omega) (by subst hg0'; exact CP0)
    have c1 := CP0.le
    have c2 := CP.bo1
    obtain ⟨⟨z, o'⟩, g3, h3, hE⟩ := bind_some hE
    simp only [emit_apply, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    obtain ⟨blk, hblk⟩ : ∃ blk : Blob, blk = ⟨[], [], Termin.eqq g0.re (g0.re + 1) (jmp0 z) (jmp0 o')⟩ := ⟨_, rfl⟩
    rw [← hblk] at k4
    have hth' : 1 ≤ o0 ∧ o0 < gA.bo := by
      rcases CP.shape with ⟨e, eb, -⟩ | ⟨e, eb, -⟩ <;> (rw [e]; omega)
    obtain ⟨E23, r3, b3, -⟩ := forl_ok h3 CP.rlt
    have Fd := forl_down h3 hth'.1 hth'.2 (by omega)
    have c3 : g3.cond = gA.cond := (kc_forl r o0).keep gA _ g3 h3
    have d2 : gA.drop = false := CP.drop.trans d0
    have d3 : g3.drop = false := E23.2.2.1.trans d2
    have reE : (g3.emitted blk).re = g3.re := by rw [emitted_re]
    have boE : (g3.emitted blk).bo = g3.bo + 1 := by rw [emitted_bo]
    have cnE : (g3.emitted blk).cond = g3.cond := rfl
    have dE : (g3.emitted blk).drop = false := by rw [emitted_drop]; exact d3
    have kE : HoonMap.get (g3.emitted blk).blocks g3.bo = some blk := emitted_get g3 blk d3
    have G3E : Grow g3 (g3.emitted blk) := grow_emit (by rw [hblk]; exact jumpsBelow_two rfl Fd.2.1 Fd.2.2)
    have GUA : GrowU g0 gA := CP.grow.toU hu
    have huA : UpBelow gA := GUA.up hu
    have GU : GrowU gA (g3.emitted blk) := (Fd.1.trans G3E).toU huA
    have E3E : Ext g3 (g3.emitted blk) := ext_emit _ _
    have cbA : CondBelow gA := CP.pfor.1.below hcb
    have cbE : CondBelow (g3.emitted blk) := fun x hx => by rw [cnE, c3] at hx; have := cbA x hx; omega
    have hak : ∀ k, k < g0.re + 2 → HoonMap.get gA.cond k = HoonMap.get g0.cond k := fun k hk => by
      rw [CP0.pfor.1.get_lt (by omega), c0']
    obtain ⟨⟨Qp, Rp⟩, pne, pj, pfl, pec⟩ := pairRun_okMd (a := g0.re) (o := g3.bo) lib Md hfb Kp Sp Sq hc
      (by omega) (by omega) dE (GU.up huA) ((hcl0.growU GUA).growU GU) cbE (by omega)
      (by rw [cnE, c3, hak _ (by omega)]; exact nk0 _ (Nat.le_refl _))
      (by rw [cnE, c3, hak _ (by omega)]; exact nk0 _ (by omega)) k4 k5 k6 k7
    obtain ⟨gL, hgL⟩ : ∃ g : Gen Map, g = { gA with re := g0.re } := ⟨_, rfl⟩
    have RA := eqqLB (Map := Map) M hfb (g2 := gA) (g3 := g3) (gE := g3.emitted blk) (gL := gL) CP.rlt CP.rkey cbA d2
      (by omega) (by rw [hak _ (by omega)]; exact nk0 _ (Nat.le_refl _))
      (by rw [hak _ (by omega)]; exact nk0 _ (by omega))
      (by rw [hgL]; exact Nat.le_refl _) (by rw [hgL]) (by rw [hgL]) (by rw [hgL]) (by rw [hgL]) h3 c3 reE boE cnE E3E GU hth'
      (by rw [kE, hblk]) Rp.toRunOKLB
    have hfr : ∀ e ∈ entries nex.laz, ∀ x, NMem e.2.sure.ned x → g0.re ≤ x := fun e he x hx => by
      rcases (Rp.eregs e he).2 x hx with ⟨e0, h0, _⟩ | h | h
      · rw [entries_ofSure] at h0; cases h0
      · simp only [ofSure, sure_mk, pairReg, NMem] at h; omega
      · omega
    have RS := collLSk (Map := Map) CP hu (fun e he => (hlab e he).1) (fun x hx => (hsl x hx).1)
      (fun e he x hx => (hed e he).2 x hx) hfr (by rw [hgL]) (by rw [hgL]) (by rw [hgL]) (by rw [hgL]; exact Nat.le_refl _)
      (by have := Rp.re; omega)
      ((condFresh_of_eq (by omega) (cnE.trans c3)).trans Rp.cfr) RA
    exact ⟨⟨_, RS⟩, pne, by omega, pfl, pec⟩

/-- `lokS_five` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_fiveMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {f fb fc : Noun}
    (M : MinkC5 lib P f fb fc) (hfb : ∃ a b, fb = C a b)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fb) ∨ hinted Md.env.cod p = some true)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) (Sq : LOKSFR (S := S) (Map := Map) lib N Md.run P fc q) :
    LOKSR (S := S) (Map := Map) true lib N Md.run P f (Nomm.n5 p q) := by
  refine ⟨fun {sup L th region g0 g1 nex} hcl hr => ?_, fun hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed
    hfl hcs hce hr => ?_⟩
  · obtain ⟨o, gE, nexF, g4, nexF', g5, nexS, g6, hE, k4, k5, k6, k7⟩ := runMd_n5_split hr
    have cq := Sq.clean (L := ofSure (lazyReg _)) trivial k4
    have cq' : Clean nexF'.laz.sure.ned := by
      rcases Kp with ⟨pp, _⟩ | hh
      · rw [(pp _), pure_apply] at k5
        simp only [Option.some.injEq, Prod.mk.injEq] at k5
        obtain ⟨rfl, rfl⟩ := k5
        exact cq
      · rcases pastL_hinted hh k5 with ⟨x1, x2, _⟩ | ⟨x1, x2⟩
        · subst x1 x2; exact cq
        · subst x1 x2; trivial
    exact clean_copyL k7 (Sp.clean (L := ofSure (lazyReg _)) trivial k6) cq'
  · obtain ⟨A, B, C', D, E⟩ := lokS_five_runMd lib Md M hfb Kp Sp Sq hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl
      hlab hnd hed hr
    exact ⟨A, B, Or.inr C', D, E⟩

/-- `jNewLS_five` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem jNewLS_fiveMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {f fb fc : Noun}
    (M : MinkC5 lib P f fb fc) (hfb : ∃ a b, fb = C a b)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fb) ∨ hinted Md.env.cod p = some true)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) (Sq : LOKSFR (S := S) (Map := Map) lib N Md.run P fc q) :
    JNewLSR (S := S) (Map := Map) Md.run (Nomm.n5 p q) :=
  fun hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (lokS_five_runMd (N := N) lib Md M hfb Kp Sp Sq hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed
      hr).2.2.1

/-- `runLC_n5_done_split` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem runMd_n5_done_split {Md : LCMod S Map} {sup : Option Nomm} {p q : Nomm} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} {goal : CGoalL S} (hg : goal = CGoalL.done ∨ ∃ z o, goal = CGoalL.pick z o)
    (hr : Md.run sup (Nomm.n5 p q) goal region g0 = some (nex, g1)) :
    ∃ (o : Nat) (gE : Gen Map) (nexF : NextL S) (g4 : Gen Map) (nexF' : NextL S) (g5 : Gen Map) (nexS : NextL S)
      (g6 : Gen Map),
      (match goal with
        | CGoalL.pick z o => emit ⟨[], [], Termin.eqq g0.re (g0.re + 1) z o⟩
        | _ => do
          let (o0, o1) ← doneBlocks
          emit ⟨[], [], Termin.eqq g0.re (g0.re + 1) (jmp0 o0) (jmp0 o1)⟩ : CM Map Nat)
        { { g0 with re := g0.re + 1 } with re := g0.re + 1 + 1 } = some (o, gE) ∧
      Md.run sup q (CGoalL.next (ofSure (lazyReg (g0.re + 1))) (jmp0 o)) region gE = some (nexF, g4) ∧
      pastL Md.env.cod nexF p region g4 = some (nexF', g5) ∧
      Md.run sup p (CGoalL.next (ofSure (lazyReg g0.re)) nexF'.th) region g5 = some (nexS, g6) ∧
      copyL nexS nexF'.laz g6 = some (nex, g1) := by
  have e5 : (Md.run sup (Nomm.n5 p q) goal region : CM Map (NextL S)) = (do
      let rp ← re
      let rq ← re
      let o ← (match goal with
        | CGoalL.pick z o => emit ⟨[], [], Termin.eqq rp rq z o⟩
        | _ => do
          let (o0, o1) ← doneBlocks
          emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩ : CM Map Nat)
      let nexq ← Md.run sup q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← pastL Md.env.cod nexq p region
      let nexp ← Md.run sup p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyL nexp nexq.laz) := by
    rcases hg with rfl | ⟨z, o, rfl⟩ <;> exact (Md.n5 _ _ _ _ _).trans rfl
  rw [e5] at hr
  obtain ⟨rp, gr1, hr1, hr⟩ := bind_some hr
  obtain ⟨rq, gr2, hr2, hr⟩ := bind_some hr
  rw [re_apply] at hr1 hr2
  simp only [Option.some.injEq, Prod.mk.injEq] at hr1 hr2
  obtain ⟨rfl, rfl⟩ := hr1
  obtain ⟨rfl, rfl⟩ := hr2
  obtain ⟨o, gE, hE, h⟩ := bind_some hr
  obtain ⟨nexF, g4, k4, h⟩ := bind_some h
  obtain ⟨nexF', g5, k5, h⟩ := bind_some h
  obtain ⟨nexS, g6, k6, k7⟩ := bind_some h
  exact ⟨o, gE, nexF, g4, nexF', g5, nexS, g6, hE, k4, k5, k6, k7⟩

/-- `five_done_pre` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem five_done_preMd {lib : Lib} {Md : LCMod S Map} {sup : Option Nomm} {p q : Nomm} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} {pk : Bool} {goal : CGoal S} (hg : SixGoal pk g0.bo goal) (b0 : 1 ≤ g0.bo)
    (d0 : g0.drop = false) (hu : UpBelow g0)
    (hcb : CondBelow g0) (h : Md.run sup (Nomm.n5 p q) goal.toL region g0 = some (nex, g1)) :
    ∃ (g' : Gen Map) (a o : Nat) (g4 g5 g6 : Gen Map) (nexF nexF' nexS : NextL S),
      Md.run sup q (CGoalL.next (ofSure (lazyReg (a + 1))) (jmp0 o)) region g' = some (nexF, g4) ∧
      pastL Md.env.cod nexF p region g4 = some (nexF', g5) ∧
      Md.run sup p (CGoalL.next (ofSure (lazyReg a)) nexF'.th) region g5 = some (nexS, g6) ∧
      copyL nexS nexF'.laz g6 = some (nex, g1) ∧
      Ext g0 g' ∧ GrowU g0 g' ∧ g'.cond = g0.cond ∧ g'.tags = g0.tags ∧ (g0.re ≤ a ∧ a + 1 < g'.re) ∧ g0.bo ≤ o ∧
      o < g'.bo ∧
      g'.drop = false ∧ Fresh g' (jmp0 o) ∧
      (∀ (cf : Map (Nat × List Nat)), (∀ k, k < g'.re → HoonMap.get cf k = HoonMap.get g0.cond k) →
        ∀ k, g0.bo ≤ k → k < g'.bo → (HoonMap.get g'.blocks k).map (unproxyBlob cf) = HoonMap.get g'.blocks k) ∧
      (∀ (c : Straight Map), Agree c g0 g' → ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ)
        (gul : Noun) (st : σ) (regs : Map (Option Noun)) (t tm : Trace) (u v : Noun), Inv st →
        Forall2 (FrameRel lib (ν st)) t tm → SkaModel.read a regs = some u → SkaModel.read (a + 1) regs = some v →
        GoalSemCM lib O c gul Inv ν (Keep g0 g' goal) st regs t tm (jmp0 o) goal
          (Tone.zero (eqCode u v))) := by
  obtain ⟨o, gE, nexF, g4, nexF', g5, nexS, g6, hE, k4, k5, k6, k7⟩ := runMd_n5_done_split hg.toL h
  obtain ⟨g0', hg0'⟩ : ∃ g : Gen Map, g = { { g0 with re := g0.re + 1 } with re := g0.re + 1 + 1 } := ⟨_, rfl⟩
  rw [← hg0'] at hE
  have r0' : g0'.re = g0.re + 2 := by rw [hg0']
  have b0' : g0'.bo = g0.bo := by rw [hg0']
  have c0' : g0'.cond = g0.cond := by rw [hg0']
  have d0' : g0'.drop = false := by rw [hg0']; exact d0
  have nk0 : ∀ x, g0.re ≤ x → HoonMap.get g0.cond x = Option.none := fun x hx => condBelow_none hcb hx
  have E0 : Ext g0 g0' := by rw [hg0']; exact (ext_re _).trans (ext_re _)
  have G0 : Grow g0 g0' := by rw [hg0']; exact (grow_re _).trans (grow_re _)
  cases goal with
  | next _ _ => exact hg.elim
  | pick z w =>
    simp only [CGoal.toL, emit_apply, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    have jz : ∀ P : Nat → Prop, JmpIn P z := fun P x hx => by simp [hg.2.1] at hx
    have jw : ∀ P : Nat → Prop, JmpIn P w := fun P x hx => by simp [hg.2.2.1] at hx
    obtain ⟨blk, hblk⟩ : ∃ blk : Blob, blk = ⟨[], [], Termin.eqq g0.re (g0.re + 1) z w⟩ := ⟨_, rfl⟩
    rw [← hblk] at k4
    have reE : (g0'.emitted blk).re = g0.re + 2 := by rw [emitted_re, r0']
    have boE : (g0'.emitted blk).bo = g0.bo + 1 := by rw [emitted_bo, b0']
    have dE : (g0'.emitted blk).drop = false := by rw [emitted_drop]; exact d0'
    have G : Grow g0 (g0'.emitted blk) :=
      G0.trans (grow_emit (by rw [hblk, b0']; exact jumpsBelow_two rfl hg.2.2.2.1 hg.2.2.2.2))
    refine ⟨_, g0.re, g0'.bo, g4, g5, g6, nexF, nexF', nexS, k4, k5, k6, k7, E0.trans (ext_emit _ _),
      G.toU hu, by rw [← c0']; rfl, by rw [hg0']; rfl, ⟨Nat.le_refl _, by omega⟩, by omega, by omega, dE,
      fresh_emitted d0' (by rw [hblk]) rfl,
      fix_of_keeps (gs := g0) rfl
        ((by rw [hg0']; exact keepsA_reg _ g0 _ (by omega) : KeepsA (fun r => HoonMap.get g0.cond r = Option.none) g0 g0').trans
          (keepsA_emitted d0' (by rw [hblk]; exact blobIn_fin ⟨nk0 _ (Nat.le_refl _), nk0 _ (by omega), jz _, jw _⟩)))
        ((by rw [hg0']; exact keeps_reg g0 _ (by omega) : Keeps g0 g0').trans
          (keeps_emitted d0' (by rw [hblk]; exact blobIn_fin ⟨by omega, by omega, jz _, jw _⟩))), ?_⟩
    intro c hc σ Inv ν O gul st regs t tm u v hI htr hu' hv'
    have hb := emitted_get' d0' (hc _ (by omega) (by rw [boE]; omega))
    have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st) regs t _ _ hb
    rw [hblk, execBlob_eqq, hu', hv'] at hj
    simp only [Option.bind_some] at hj
    by_cases e : u = v
    · rw [if_pos e] at hj
      simp only [eqCode, if_pos e]
      exact ⟨fun _ => ⟨st, regs, hI, Needs.le_refl _, trivial, fun _ _ => rfl, hj⟩, fun e1 => by simp at e1,
        fun e0 _ => absurd rfl e0⟩
    · rw [if_neg e] at hj
      simp only [eqCode, if_neg e]
      exact ⟨fun e0 => by simp at e0, fun _ => ⟨st, regs, hI, Needs.le_refl _, trivial, fun _ _ => rfl, hj⟩,
        fun _ e1 => absurd rfl e1⟩
  | done =>
    simp only [CGoal.toL] at hE
    obtain ⟨⟨o0, o1⟩, g2, h2, hE⟩ := bind_some hE
    have B := doneBlocks_down h2 (by omega)
    obtain ⟨D, er, eb, rfl, rfl, DB⟩ := doneBlocks_ok h2
    simp only [emit_apply, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    have c2 : g2.cond = g0.cond := by rw [kc_doneBlocks.keep g0' _ g2 h2, c0']
    have d2 : g2.drop = false := D.2.2.1.trans d0'
    obtain ⟨blk, hblk⟩ : ∃ blk : Blob, blk = ⟨[], [], Termin.eqq g0.re (g0.re + 1) (jmp0 g0'.bo) (jmp0 (g0'.bo + 1))⟩ :=
      ⟨_, rfl⟩
    rw [← hblk] at k4
    have reE : (g2.emitted blk).re = g2.re := by rw [emitted_re]
    have boE : (g2.emitted blk).bo = g2.bo + 1 := by rw [emitted_bo]
    have cnE : (g2.emitted blk).cond = g0.cond := by rw [← c2]; rfl
    have dE : (g2.emitted blk).drop = false := by rw [emitted_drop]; exact d2
    have G : Grow g0 (g2.emitted blk) :=
      G0.trans (B.1.trans (grow_emit (by rw [hblk]; exact jumpsBelow_two rfl B.2.1 B.2.2)))
    refine ⟨_, g0.re, g2.bo, g4, g5, g6, nexF, nexF', nexS, k4, k5, k6, k7, E0.trans (D.trans (ext_emit _ _)),
      G.toU hu, cnE, by rw [show (g2.emitted blk).tags = g2.tags from rfl, kt_doneBlocks.keep g0' _ g2 h2, hg0'],
      ⟨Nat.le_refl _, by omega⟩, by omega, by omega, dE, fresh_emitted d2 (by rw [hblk]) rfl,
      fix_of_keeps (gs := g0) rfl
        ((by rw [hg0']; exact keepsA_reg _ g0 _ (by omega) : KeepsA (fun r => HoonMap.get g0.cond r = Option.none) g0 g0').trans
          ((keepsA_doneBlocks d0' (fun r hr => nk0 r (by omega)) h2).trans
            (keepsA_emitted d2 (by rw [hblk]; exact blobIn_fin ⟨nk0 _ (Nat.le_refl _), nk0 _ (by omega),
              jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩))))
        ((by rw [hg0']; exact keeps_reg g0 _ (by omega) : Keeps g0 g0').trans ((keeps_doneBlocks d0' h2).trans
          (keeps_emitted d2 (by rw [hblk]; exact blobIn_fin ⟨by omega, by omega, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩)))), ?_⟩
    intro c hc σ Inv ν O gul st regs t tm u v hI htr hu' hv'
    have hb := emitted_get' d2 (hc _ (by omega) (by rw [boE]; omega))
    have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st) regs t _ _ hb
    rw [hblk, execBlob_eqq, hu', hv'] at hj
    simp only [Option.bind_some] at hj
    have DB' := DB c d0' ((hc.right E0).left D (ext_emit _ _)) lib σ O st regs t gul
    by_cases e : u = v
    · rw [if_pos e] at hj
      simp only [eqCode, if_pos e]
      exact ⟨Tone.zero (A 0), st, hI, Needs.le_refl _, hj.trans DB'.1, ToneRel.zero _⟩
    · rw [if_neg e] at hj
      simp only [eqCode, if_neg e]
      exact ⟨Tone.zero (A 1), st, hI, Needs.le_refl _, hj.trans DB'.2, ToneRel.zero _⟩

/-- `five_doneB` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem five_doneBMd (lib : Lib) {N : Needs} {p q : Nomm} {Md : LCMod S Map} {P : Noun → Prop} {f fb fc : Noun}
    (M : MinkC5 lib P f fb fc) (hfb : ∃ a b, fb = C a b)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fb) ∨ hinted Md.env.cod p = some true)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) (Sq : LOKSFR (S := S) (Map := Map) lib N Md.run P fc q)
    {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hcount : sixCount (Nomm.n5 p q) ≤ 255) (b0 : 1 ≤ g0.bo)
    (d0 : g0.drop = false) (hu : UpBelow g0) (hcl0 : Clear g0) (hcb : CondBelow g0)
    (h : Md.run sup (Nomm.n5 p q) CGoalL.done region g0 = some (nex, g1)) :
    DoneOK lib N P f g0 g1 nex := by
  have hc : sixCount p ≤ 255 ∧ sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
  obtain ⟨g', a, o, g4, g5, g6, nexF, nexF', nexS, k4, k5, k6, k7, E, GU, cn, -, ha, ho0, ho, hd, hfr, hfix, hblk⟩ :=
    five_done_preMd (lib := lib) (goal := CGoal.done) rfl b0 d0 hu hcb h
  obtain ⟨⟨Qp, Rp⟩, pne, -, pfl, pec⟩ := pairRun_okMd (a := a) (o := o) lib Md hfb Kp Sp Sq hc
    (by omega) ho hd (GU.up hu) (hcl0.growU GU) (CondFresh.below (condFresh_of_eq E.1 cn) hcb) (by omega)
    (by rw [cn]; exact condBelow_none hcb ha.1) (by rw [cn]; exact condBelow_none hcb (by omega)) k4 k5 k6 k7
  have RG := Rp.toRunOKLB.toGB (fun r hr => by
    have h' : r = a ∨ r = a + 1 := hr
    omega)
  refine ⟨pairGTB_ok M hfb E GU cn ha ho hfr RG hfix hblk, pne, pfl, ?_, pec⟩
  -- `Clean`: as `lokS_fiveMd`
  have cq := Sq.clean (L := ofSure (lazyReg _)) trivial k4
  have cq' : Clean nexF'.laz.sure.ned := by
    rcases Kp with ⟨pp, _⟩ | hh
    · rw [(pp _), pure_apply] at k5
      simp only [Option.some.injEq, Prod.mk.injEq] at k5
      obtain ⟨rfl, rfl⟩ := k5
      exact cq
    · rcases pastL_hinted hh k5 with ⟨x1, x2, _⟩ | ⟨x1, x2⟩
      · subst x1 x2; exact cq
      · subst x1 x2; trivial
  exact clean_copyL k7 (Sp.clean (L := ofSure (lazyReg _)) trivial k6) cq'

/-- `lokS_cons_runH` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_cons_runHMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {fh ft : Noun}
    (hfh : ∃ x y, fh = C x y)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fh) ∨ hinted Md.env.cod p = some true)
    (Kq : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex q region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P ft) ∨ hinted Md.env.cod q = some true)
    (Jq : hinted Md.env.cod q = some true → JNewLSR (S := S) (Map := Map) Md.run q)
    (hqh : hinted Md.env.cod q = some true)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fh p) (Sq : LOKSR (S := S) (Map := Map) false lib N Md.run P ft q)
    {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (hcount : sixCount (Nomm.cons p q) ≤ 255) (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0)
    (hcl0 : Clear g0) (hcb : CondBelow g0) (h1 : 1 ≤ th.there) (h2 : th.there < g0.bo) (hta : th.args = [])
    (ht : th.there ∉ (entries L).map Prod.fst) (hsd : Distinct L.sure.ned)
    (hsl : ∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hlab : ∀ e ∈ entries L, e.1 < g0.bo ∧ ∃ B th', HoonMap.get g0.blocks e.1 = some ⟨[], B, Termin.hop th'⟩)
    (hnd : ((entries L).map Prod.fst).Nodup)
    (hed : ∀ e ∈ entries L, Distinct e.2.sure.ned ∧
      ∀ x, NMem e.2.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none)
    (hfl : Flat L) (hcs : Clean L.sure.ned) (hce : ∀ e ∈ entries L, Clean e.2.sure.ned)
    (hr : Md.run sup (Nomm.cons p q) (CGoalL.next L th) region g0 = some (nex, g1)) :
    (∃ Q, RunOKLS (Map := Map) lib N P (C fh ft) L th Q false g0 g1 nex) ∧
      nex.th.there ∉ (entries nex.laz).map Prod.fst ∧ g0.bo ≤ nex.th.there ∧ Flat nex.laz ∧
      (∀ e ∈ entries nex.laz, Clean e.2.sure.ned) := by
  have e : (Md.run sup (Nomm.cons p q) (CGoalL.next L th) region : CM Map (NextL S)) = (do
        let (hed, tel, o) ← splitL ⟨L, th⟩
        let nexh ← pastL Md.env.cod ⟨hed, jmp0 o⟩ q region
        let nex2 ← Md.run sup q (CGoalL.next tel nexh.th) region
        let nex2 ← pastL Md.env.cod nex2 p region
        let nex1 ← Md.run sup p (CGoalL.next nexh.laz nex2.th) region
        copyL nex1 nex2.laz) := (Md.cons _ _ _ _ _).trans rfl
  rw [e] at hr
  obtain ⟨⟨hed, tel, o⟩, g'', hs, hr⟩ := bind_some hr
  simp only at hr
  obtain ⟨nexh, gb, hph, hr⟩ := bind_some hr
  obtain ⟨nexq, g1', h3, hr⟩ := bind_some hr
  obtain ⟨nexq', g1'', hp2, hr⟩ := bind_some hr
  obtain ⟨nexp, g2, h4, hcp⟩ := bind_some hr
  -- the two `+past`s
  have pcase : (nexh = ⟨hed, jmp0 o⟩ ∧ gb = g'' ∧ ((∀ x, FitsS hed.sure x) ∨ TotalC lib P ft)) ∨
      (hinted Md.env.cod q = some true ∧
        nexh = ⟨Lazy.mk Sure.bunt [] ((g''.bo, Lazy.mk hed.sure hed.fork []) :: hed.bond), jmp0 g''.bo⟩ ∧
        gb = (g''.emitted ⟨[], [], Termin.hop (jmp0 o)⟩).tagged g''.bo region) := by
    rcases Kq with ⟨qp, Mq⟩ | hq
    · rw [(qp _), pure_apply] at hph
      simp only [Option.some.injEq, Prod.mk.injEq] at hph
      exact Or.inl ⟨hph.1.symm, hph.2.symm, Or.inr (Mq)⟩
    · rcases pastL_hinted hq hph with ⟨x1, x2, en, es, _⟩ | ⟨x1, x2⟩
      · exact Or.inl ⟨x1, x2, Or.inl (fun x => fitsS_trivial en es x)⟩
      · exact Or.inr ⟨hq, x1, x2⟩
  have FH : FlagFree nexh.laz := by
    rcases pastL_hinted hqh hph with ⟨x1, -, en, -⟩ | ⟨x1, -⟩ <;> rw [x1]
    · exact Or.inl en
    · exact Or.inl rfl
  have tcase : (nexq' = nexq ∧ g1'' = g1' ∧ ((∀ s, FitsS nexq.laz.sure s) ∨ TotalC lib P fh)) ∨
      (nexq' = ⟨Lazy.mk Sure.bunt [] ((g1'.bo, Lazy.mk nexq.laz.sure nexq.laz.fork []) :: nexq.laz.bond),
          jmp0 g1'.bo⟩ ∧
        g1'' = (g1'.emitted ⟨[], [], Termin.hop nexq.th⟩).tagged g1'.bo region) := by
    rcases Kp with ⟨pp, Mp⟩ | hp
    · rw [(pp _), pure_apply] at hp2
      simp only [Option.some.injEq, Prod.mk.injEq] at hp2
      exact Or.inl ⟨hp2.1.symm, hp2.2.symm, Or.inr (Mp)⟩
    · rcases pastL_hinted hp hp2 with ⟨x1, x2, en, es, _⟩ | ⟨x1, x2⟩
      · exact Or.inl ⟨x1, x2, Or.inl (fun x => fitsS_trivial en es x)⟩
      · exact Or.inr ⟨x1, x2⟩
  have eL := entries_flat hfl
  obtain ⟨sH, sT, gS, bh, bt, hsS, hSB, rfl, rfl⟩ := splitL_flat hfl hs
  -- the sure part (as `consLC_runN`)
  have hok : GoalOK g0 (CGoal.next L.sure th) := ⟨hsd, fun r hr => (hsl r hr).1⟩
  have hkg : ∀ r, NMem L.sure.ned r → HoonMap.get g0.cond r = Option.none := fun r hr => (hsl r hr).2
  obtain ⟨eo, E2, _, Mh, Mt, SP⟩ := split_ok hsS
  obtain ⟨Dh, Dt, Dht, F, B⟩ := SP hok.1 hok.2
  obtain ⟨G2, eo', lt2, _⟩ := split_down hsS h1 h2 d0
  simp only at eo'
  subst eo
  have CS := clean_split hsS hcs
  simp only at CS
  have c2 : gS.cond = g0.cond := (kc_split _).keep _ _ _ hsS
  have d2 : gS.drop = false := E2.2.2.1.trans d0
  have G2U : GrowU g0 gS := G2.toU hu
  have u2 : UpBelow gS := G2U.up hu
  have lt2' : ∀ (n : Need), (∀ y, NMem n y → NMem L.sure.ned y ∨ (g0.re ≤ y ∧ y < gS.re)) →
      ∀ y, NMem n y → y < gS.re := fun n M y hy => by
    rcases M y hy with a | ⟨_, a⟩
    · exact Nat.lt_of_lt_of_le (hok.2 y a) E2.1
    · exact a
  have cl2 : Clear gS := hcl0.growU G2U
  have cf2 : CondFresh g0 gS := condFresh_of_eq E2.1 c2
  have cb2 : CondBelow gS := cf2.below hcb
  have AS : AboveIn (fun r => HoonMap.get g0.cond r = Option.none) g0.bo gS :=
    (keepsA_split (P := fun r => HoonMap.get g0.cond r = Option.none) d0 hkg (jmpIn_nil hta)
      (fun r hr => condBelow_none hcb hr) hsS).1.ab _ (aboveIn_start _ g0)
  have BS : BelowIn g0.bo gS :=
    (keeps_split d0 (fun r hr => hok.2 r hr) (jmpIn_nil hta) hsS).1.bel _ (belowIn_start g0)
  have hfix : ∀ (cf : Map (Nat × List Nat)), (∀ k, k < gS.re → HoonMap.get cf k = HoonMap.get g0.cond k) →
      ∀ k, g0.bo ≤ k → k < gS.bo → (HoonMap.get gS.blocks k).map (unproxyBlob cf) = HoonMap.get gS.blocks k := by
    intro cf hcf k h0 h1'
    have u0 : ∀ x, x < gS.re → unproxy cf x = unproxy g0.cond x := unproxy_agree (fun k hk => hcf k hk)
    have u1 : ∀ x, HoonMap.get g0.cond x = Option.none → unproxy g0.cond x = id x := fun x hx => unproxy_none hx
    cases hg : HoonMap.get gS.blocks k with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      rw [unproxyBlob, renBlob_congr u0 (BS k b h0 h1' hg), renBlob_congr u1 (AS k b h0 h1' hg), renBlob_id]
  have hblk : ∀ (c : Straight Map), Agree c g0 gS →
      ∀ (σ : Type) (O : Oracle σ) st regs t gul x y, FitsS sH x → FitsS sT y → HoldsN sH.ned regs x →
        HoldsN sT.ned regs y →
          GoalSem lib O c gul st (Keep g0 gS (CGoal.next L.sure th)) regs t (jmp0 g0.bo) (CGoal.next L.sure th)
            (some (C x y)) := by
    intro c hc σ O st' regs t gul x y fx fy hx hy
    refine ⟨fun _ => ?_, fun hn => absurd ((F x y).mpr ⟨fx, fy⟩) hn⟩
    obtain ⟨R', hl, u, e⟩ := B d0 c hc lib σ O st' t regs x y gul hx hy
    exact ⟨R', hl, fun r ⟨_, k⟩ => u r k, e⟩
  have hnot : ∀ x y, ¬ FitsS sH x ∨ ¬ FitsS sT y → ¬ FitsS L.sure (C x y) := fun x y hn hf => by
    rcases hn with a | a
    · exact a ((F x y).mp hf).1
    · exact a ((F x y).mp hf).2
  have Mf := fun {s gul : Noun} {n : Nat} {tm : Trace} {r : Tone} (_ : P s)
      (hm : minkF lib gul n tm s (C fh ft) = some r) => minkF_consG hfh hm
  have Mb := fun {s gul : Noun} {tm : Trace} {rh : Tone} (_ : P s) (hh : Mink lib gul tm s fh rh) =>
    mink_consG_bwd (ft := ft) hfh hh
  -- the bonds
  have hblS : ∀ e ∈ L.bond, ∃ B fin, HoonMap.get gS.blocks e.1 = some ⟨[], B, fin⟩ := fun e he => by
    obtain ⟨hlt, B, th', hb⟩ := hlab e (by rw [eL]; exact he)
    exact ⟨B, _, by rw [E2.2.2.2 _ hlt]; exact hb⟩
  obtain ⟨PB, PBP, PBo, fbh, fbt, ebh, ebt, SPL⟩ := splitAt_of_splitBs (Map := Map) (sh0 := sH) (st0 := sT) hfl.2 hSB
    d2 (by rw [← eL]; exact hnd) hblS
    (fun e he => ⟨(hed e (by rw [eL]; exact he)).1, fun x hx => by
      have := ((hed e (by rw [eL]; exact he)).2 x hx).1; have := E2.1; omega⟩)
    (fun e he => hce e (by rw [eL]; exact he))
  -- the halves
  have fH : Flat (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) :=
    flat_mk (fun e he => fbh e (List.mem_filter.mp he).1)
  have fT : Flat (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))) :=
    flat_mk (fun e he => fbt e (List.mem_filter.mp he).1)
  have eH := entries_flat fH
  have eT := entries_flat fT
  have hhl : ∀ e ∈ (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond, e.1 ∈ L.bond.map Prod.fst := fun e he => by
    rw [← ebh]; exact List.mem_map_of_mem (List.mem_filter.mp he).1
  have htl : ∀ e ∈ (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))).bond, e.1 ∈ L.bond.map Prod.fst := fun e he => by
    rw [← ebt]; exact List.mem_map_of_mem (List.mem_filter.mp he).1
  have hnL : (L.bond.map Prod.fst).Nodup := by rw [← eL]; exact hnd
  have hhn : ((mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond.map Prod.fst).Nodup :=
    (show (bh.map Prod.fst).Nodup by rw [ebh]; exact hnL).sublist (List.Sublist.map _ List.filter_sublist)
  have htn : ((mk sT [] (bt.filter fun e => !(lazyEmpty e.2))).bond.map Prod.fst).Nodup :=
    (show (bt.map Prod.fst).Nodup by rw [ebt]; exact hnL).sublist (List.Sublist.map _ List.filter_sublist)
  have labL : ∀ k, k ∈ L.bond.map Prod.fst → k < g0.bo := fun k hk => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact (hlab e (by rw [eL]; exact he)).1
  have halfE : ∀ (half : Bool) e, e ∈ (if half then (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond
      else (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))).bond) → ∃ eb ∈ L.bond, ∃ sh st,
      SplitAt (Map := Map) eb (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))
        (PB eb.1) gS.re g''.re sh st ∧ e = (eb.1, ofSure (if half then sh else st)) := by
    intro half e he
    cases half
    · simp only [Bool.false_eq_true, if_false] at he ⊢
      obtain ⟨eb, heb, ee⟩ := List.mem_map.mp (htl e he)
      obtain ⟨sh, st, SA⟩ := SPL eb heb
      rcases SA.int with a | ⟨a, _⟩
      · exact ⟨eb, heb, sh, st, SA, eq_of_label htn he a ee.symm⟩
      · exact absurd (by rw [ee]; exact List.mem_map_of_mem he) a
    · simp only [if_true] at he ⊢
      obtain ⟨eb, heb, ee⟩ := List.mem_map.mp (hhl e he)
      obtain ⟨sh, st, SA⟩ := SPL eb heb
      rcases SA.inh with a | ⟨a, _⟩
      · exact ⟨eb, heb, sh, st, SA, eq_of_label hhn he a ee.symm⟩
      · exact absurd (by rw [ee]; exact List.mem_map_of_mem he) a
  have d'' : g''.drop = false := PBP.drop.trans d2
  have u'' : UpBelow g'' := PBP.upBelow u2
  have cl'' : Clear g'' := PBP.clear cl2
  have cb'' : CondBelow g'' := PBP.condBelow cb2
  have c'' : g''.cond = g0.cond := PBP.cond.trans c2
  have bo'' : g''.bo = gS.bo := PBP.bo
  have re'' : gS.re ≤ g''.re := PBP.re
  have re0 := E2.1
  have nk'' : ∀ x, (NMem L.sure.ned x ∨ (∃ e ∈ L.bond, NMem e.2.sure.ned x) ∨ g0.re ≤ x) →
      HoonMap.get g''.cond x = Option.none := fun x hx => by
    rw [c'']
    rcases hx with a | ⟨e, he, a⟩ | a
    · exact hkg x a
    · exact ((hed e (by rw [eL]; exact he)).2 x a).2
    · exact condBelow_none hcb a
  -- the head's park, as facts about `gb` and `nexh`
  have PK : Ext g'' gb ∧ GrowU g'' gb ∧ gb.cond = g''.cond ∧ gb.re = g''.re ∧ g''.bo ≤ gb.bo ∧
      gb.drop = false ∧ (∀ k, k < g''.bo → HoonMap.get gb.blocks k = HoonMap.get g''.blocks k) ∧
      1 ≤ nexh.th.there ∧ g0.bo ≤ nexh.th.there ∧ nexh.th.there < gb.bo ∧ nexh.th.args = [] := by
    rcases pcase with ⟨rfl, rfl, _⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨Ext.refl _, GrowU.refl _, rfl, rfl, Nat.le_refl _, d'', fun _ _ => rfl, b0, Nat.le_refl _,
        by simp only [jmp0]; omega, rfl⟩
    · refine ⟨(ext_emit _ _).trans (ext_tagged _ _ _), (growU_emit (b := ⟨[], [], Termin.hop (jmp0 g0.bo)⟩)
        (fun j hj => by simp only [finJumps, List.mem_singleton] at hj; subst hj; simp only [jmp0]; omega) u'').trans
        (growU_tagged _ _ _), by rw [tagged_cond]; rfl, by simp [Gen.emitted], by simp [Gen.emitted],
        by simp [Gen.emitted, d''], fun k hk => ?_, by simp only [jmp0]; omega, by simp only [jmp0]; omega,
        by simp [jmp0, Gen.emitted], rfl⟩
      simp only [tagged_blocks, Gen.emitted, d'', Bool.false_eq_true, ↓reduceIte, HoonMap.get_put]
      rw [if_neg (by omega)]
  obtain ⟨hgb, hgbU, hgbc, hgbre, bgb, dgb, kgb, j1, j0, j2, ja⟩ := PK
  have ugb : UpBelow gb := hgbU.up u''
  have clgb : Clear gb := cl''.growU hgbU
  have cbgb : CondBelow gb := (condFresh_of_eq (by omega) hgbc).below cb''
  have HG : (nexh.th = jmp0 g0.bo ∧ nexh.laz = (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) ∧
        ((∀ x, FitsS (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).sure x) ∨ TotalC lib P ft)) ∨
      (nexh.th = jmp0 g''.bo ∧
        nexh.laz = Lazy.mk Sure.bunt [] ((g''.bo, ofSure (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).sure) :: (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))).bond) ∧
        g''.bo < gb.bo ∧ HoonMap.get gb.blocks g''.bo = some ⟨[], [], Termin.hop (jmp0 g0.bo)⟩ ∧
        hinted Md.env.cod q = some true) := by
    rcases pcase with ⟨rfl, rfl, hf⟩ | ⟨hq, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, hf⟩
    · refine Or.inr ⟨rfl, rfl, by simp [Gen.emitted], ?_, hq⟩
      simp only [tagged_blocks, Gen.emitted, d'', Bool.false_eq_true, ↓reduceIte, HoonMap.get_put]
  -- the tail
  have hcq : sixCount q ≤ 255 := by simp only [sixCount] at hcount; omega
  have hcp' : sixCount p ≤ 255 := by simp only [sixCount] at hcount; omega
  obtain ⟨⟨Qt, Rq⟩, jq1, jq2, fq, cqE⟩ := Sq.run (sup := sup) (region := region) (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))))
    (th := nexh.th) hcq (by omega) dgb ugb clgb cbgb j1 j2 ja
    (fun hm => by
      rw [eT] at hm
      obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
      have := labL _ (htl e he); omega)
    Dt (fun x hx => ⟨by have := lt2' _ Mt x hx; omega, by rw [hgbc]; exact nk'' x (by
      rcases Mt x hx with a | a
      · exact Or.inl a
      · exact Or.inr (Or.inr a.1))⟩)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      obtain ⟨hlt, B, th', hb⟩ := hlab eb (by rw [eL]; exact heb)
      exact ⟨by omega, _, th', by rw [kgb _ (by omega)]; exact PBP.blk (by rw [E2.2.2.2 _ hlt]; exact hb)⟩)
    (by rw [eT]; exact htn)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      refine ⟨SA.dt, fun x hx => ?_⟩
      rw [hgbc]
      rcases SA.mt x hx with a | a
      · exact ⟨by have := ((hed eb (by rw [eL]; exact heb)).2 x a).1; omega, nk'' x (Or.inr (Or.inl ⟨eb, heb, a⟩))⟩
      · exact ⟨by omega, nk'' x (Or.inr (Or.inr (by omega)))⟩)
    fT CS.2
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      exact SA.ct) h3
  have JQ : hinted Md.env.cod q = some true → gb.bo ≤ nexq.th.there := fun hq => Jq hq (sup := sup) (region := region) (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))))
    (th := nexh.th) hcq (by omega) dgb ugb clgb cbgb j1 j2 ja
    (fun hm => by
      rw [eT] at hm
      obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
      have := labL _ (htl e he); omega)
    Dt (fun x hx => ⟨by have := lt2' _ Mt x hx; omega, by rw [hgbc]; exact nk'' x (by
      rcases Mt x hx with a | a
      · exact Or.inl a
      · exact Or.inr (Or.inr a.1))⟩)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      obtain ⟨hlt, B, th', hb⟩ := hlab eb (by rw [eL]; exact heb)
      exact ⟨by omega, _, th', by rw [kgb _ (by omega)]; exact PBP.blk (by rw [E2.2.2.2 _ hlt]; exact hb)⟩)
    (by rw [eT]; exact htn)
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      refine ⟨SA.dt, fun x hx => ?_⟩
      rw [hgbc]
      rcases SA.mt x hx with a | a
      · exact ⟨by have := ((hed eb (by rw [eL]; exact heb)).2 x a).1; omega, nk'' x (Or.inr (Or.inl ⟨eb, heb, a⟩))⟩
      · exact ⟨by omega, nk'' x (Or.inr (Or.inr (by omega)))⟩)
    fT CS.2
    (fun e he => by
      rw [eT] at he
      obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE false e he
      exact SA.ct) h3
  have bq0 := Rq.bo
  -- the tail with its `+past`
  have Rq' : RunOKLS (Map := Map) lib N P ft (mk sT [] (bt.filter fun e => !(lazyEmpty e.2))) nexh.th Qt false gb g1'' nexq' := by
    rcases tcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩
    · exact Rq
    · exact Rq.past (fun r hr => by have := lt2' _ Mt r hr; omega) (fun e he => by
        rw [eT] at he; have := labL _ (htl e he); omega) ja (Rq.drop.trans dgb) (Rq.grow.up ugb) region
  have fq' : Flat nexq'.laz ∧ (∀ e ∈ entries nexq'.laz, Clean e.2.sure.ned) ∧ Clean nexq'.laz.sure.ned ∧
      ((∀ s, FitsS nexq'.laz.sure s) ∨ TotalC lib P fh) := by
    rcases tcase with ⟨rfl, rfl, hf⟩ | ⟨rfl, rfl⟩
    · exact ⟨fq, cqE, Sq.clean (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))) CS.2 h3, hf⟩
    · have fl : Flat (Lazy.mk (Sure.bunt : Sure S) [] ((g1'.bo, Lazy.mk nexq.laz.sure nexq.laz.fork []) ::
          nexq.laz.bond)) := flat_mk (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · show Lazy.mk nexq.laz.sure nexq.laz.fork [] = ofSure nexq.laz.sure
          rw [fq.1]; rfl
        · exact fq.2 e he)
      refine ⟨fl, fun e he => ?_, trivial, Or.inl (fun s => fitsS_bunt s)⟩
      rw [entries_flat fl] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Sq.clean (L := (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))) CS.2 h3
      · exact cqE e (by rw [entries_flat fq]; exact he)
  have JT : nexq'.th.there ∉ (entries nexh.laz).map Prod.fst ∧ g0.bo ≤ nexq'.th.there := by
    have tq : g0.bo ≤ nexq'.th.there ∧
        (hinted Md.env.cod q = some true → gb.bo ≤ nexq'.th.there) := by
      rcases tcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, fun hq => JQ hq⟩
        rcases jq2 with a | a
        · rw [a]; exact j0
        · omega
      · simp only [jmp0]; exact ⟨by omega, fun _ => by omega⟩
    refine ⟨fun hm => ?_, tq.1⟩
    obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
    have fLh : Flat nexh.laz := by
      rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
      · exact fH
      · exact flat_mk (fun e he => by
          rcases List.mem_cons.mp he with rfl | he
          · rfl
          · exact fbh e (List.mem_filter.mp he).1)
    rw [entries_flat fLh] at he
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, e3, -, hq⟩
    · rw [e1] at he; have := labL _ (hhl e he); have := tq.1; omega
    · rw [e1] at he
      rcases List.mem_cons.mp he with rfl | he
      · have := tq.2 hq; simp at ee; omega
      · have := labL _ (hhl e he); have := tq.1; omega
  -- the head's goal
  have fLh : Flat nexh.laz := by
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
    · exact fH
    · exact flat_mk (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact fbh e (List.mem_filter.mp he).1)
  have eLh := entries_flat fLh
  have mH : ∀ e ∈ entries nexh.laz, e ∈ entries (mk sH [] (bh.filter fun e => !(lazyEmpty e.2))) ∨
      (e = (g''.bo, ofSure sH) ∧ g''.bo < gb.bo ∧
        HoonMap.get gb.blocks g''.bo = some ⟨[], [], Termin.hop (jmp0 g0.bo)⟩) := fun e he => by
    rw [eLh] at he
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, e2, e3, -⟩
    · rw [e1] at he; exact Or.inl (by rw [eH]; exact he)
    · rw [e1] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr ⟨rfl, e2, e3⟩
      · exact Or.inl (by rw [eH]; exact he)
  have sLh : nexh.laz.sure = sH ∨ nexh.laz.sure = Sure.bunt := by
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have nLh : ((entries nexh.laz).map Prod.fst).Nodup := by
    rw [eLh]
    rcases HG with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1]
    · exact hhn
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, hhn⟩
      obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
      have ee' : e.1 = g''.bo := ee
      have := labL _ (hhl e he); omega
  have cLh : Clean nexh.laz.sure.ned := by
    rcases sLh with e | e <;> rw [e]
    · exact CS.1
    · trivial
  -- the head
  have u1 : UpBelow g1'' := Rq'.grow.up ugb
  have cl1 : Clear g1'' := clgb.growU Rq'.grow
  have cb1 : CondBelow g1'' := Rq'.cfr.below cbgb
  have hq1 := Rq'.lo
  have hq2 := Rq'.hi
  have rq := Rq'.re
  have bq := Rq'.bo
  have regH : ∀ x, NMem sH.ned x → x < g1''.re ∧ HoonMap.get g1''.cond x = Option.none := fun x hx =>
    ⟨by have := lt2' _ Mh x hx; omega, by
      rw [Rq'.cfr.get_lt (by have := lt2' _ Mh x hx; omega), hgbc]
      exact nk'' x (by
        rcases Mh x hx with a | a
        · exact Or.inl a
        · exact Or.inr (Or.inr a.1))⟩
  obtain ⟨⟨Qh, Rp⟩, jp1, jp2, fp, cpE⟩ := Sp.run (sup := sup) (region := region) (L := nexh.laz) FH hcp' (by omega)
    (Rq'.drop.trans dgb) u1 cl1 cb1 hq1 hq2 (nextArgs_nil Rq'.ent ja) JT.1
    (by rcases sLh with e | e <;> rw [e]
        · exact Dh
        · trivial)
    (fun x hx => by
      rcases sLh with e | e <;> rw [e] at hx
      · exact regH x hx
      · simp [Sure.bunt, NMem] at hx)
    (fun e he => by
      rcases mH e he with he | ⟨rfl, lt, hb⟩
      · rw [eH] at he
        obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE true e he
        obtain ⟨hlt, B, th', hb⟩ := hlab eb (by rw [eL]; exact heb)
        have hb'' : HoonMap.get gb.blocks eb.1 = some ⟨[], PB eb.1 ++ B, Termin.hop th'⟩ := by
          rw [kgb _ (by omega)]; exact PBP.blk (by rw [E2.2.2.2 _ hlt]; exact hb)
        refine ⟨by omega, ?_⟩
        by_cases hm : eb.1 ∈ (entries (mk sT [] (bt.filter fun e => !(lazyEmpty e.2)))).map Prod.fst
        · obtain ⟨e0, h0, e0e⟩ := List.mem_map.mp hm
          obtain ⟨F0, hF0, -⟩ := Rq'.front e0 h0
          rw [← e0e] at hb''
          exact ⟨_, th', by rw [← e0e]; exact hF0 _ _ hb''⟩
        · exact ⟨_, th', by rw [Rq'.keep _ (by omega) hm]; exact hb''⟩
      · refine ⟨by omega, [], jmp0 g0.bo, ?_⟩
        rw [Rq'.keep _ lt (fun hm => by
          rw [eT] at hm
          obtain ⟨e, he, ee⟩ := List.mem_map.mp hm
          have := labL _ (htl e he); omega)]
        exact hb)
    nLh
    (fun e he => by
      rcases mH e he with he | ⟨rfl, -, -⟩
      · rw [eH] at he
        obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE true e he
        refine ⟨SA.dh, fun x hx => ?_⟩
        rcases SA.mh x hx with a | a
        · have := ((hed eb (by rw [eL]; exact heb)).2 x a).1
          exact ⟨by omega, by rw [Rq'.cfr.get_lt (by omega), hgbc]; exact nk'' x (Or.inr (Or.inl ⟨eb, heb, a⟩))⟩
        · exact ⟨by omega, by rw [Rq'.cfr.get_lt (by omega), hgbc]; exact nk'' x (Or.inr (Or.inr (by omega)))⟩
      · exact ⟨Dh, regH⟩)
    fLh cLh
    (fun e he => by
      rcases mH e he with he | ⟨rfl, -, -⟩
      · rw [eH] at he
        obtain ⟨eb, heb, sh, st, SA, rfl⟩ := halfE true e he
        exact SA.ch
      · exact CS.1) h4
  -- the copy
  obtain ⟨n, g3', r, hc, hM, rfl⟩ := copyL_flat' fp fq'.1 hcp
  obtain ⟨R, hth, eth, fR, cR, lR⟩ := pairLS_ok (Fin := fun _ _ _ x y r => r = Tone.zero (C x y))
    (FinB := fun _ _ x y r => r = Tone.zero (C x y)) (hed := mk sH [] (bh.filter fun e => !(lazyEmpty e.2)))
    (tel := mk sT [] (bt.filter fun e => !(lazyEmpty e.2))) Mf Mb (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    hfl hnL hkg
    (fun e he => ⟨(hlab e (by rw [eL]; exact he)).1, (hlab e (by rw [eL]; exact he)).2,
      (hed e (by rw [eL]; exact he)).1, (hed e (by rw [eL]; exact he)).2⟩)
    hok E2 G2U c2 hcb Mh Mt Dht PBP PBo fH fT SPL hhl htl hhn htn hgb hgbU hgbc hgbre
    (HG.imp id (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)) fq'.2.2.2
    Rq' Rp fq'.1 fp fq'.2.1 cpE fq'.2.2.1 (Sp.clean (L := nexh.laz) cLh h4) hc hM hu d0 hfix
    (fun _ _ _ x y r hn hr => Or.inr ⟨C x y, hr, hnot x y hn⟩)
    (fun _ _ x y hn => ⟨_, rfl, Or.inr ⟨C x y, rfl, hnot x y hn⟩⟩)
    (fun c hc σ Inv ν O n gul hS hF st' regs t tm x y n' r _ hI htr fx fy hx hy hr => by
      subst hr
      exact goalSemC_of_goalSem hI htr _ (some (C x y)) (hblk c hc σ O st' regs t gul x y fx fy hx hy))
    (fun c hc σ Inv ν O gul hS hB st' regs t tm x y hI htr fx fy hx hy res _ =>
      ⟨_, rfl, goalSemC_of_goalSem hI htr _ (some (C x y)) (hblk c hc σ O st' regs t gul x y fx fy hx hy)⟩)
  refine ⟨⟨_, R⟩, fun hm => ?_, hth, fR, cR⟩
  obtain ⟨e', he', ee⟩ := List.mem_map.mp hm
  have := lR e' he'
  have hthe : (pairRes n r nexq'.laz.bond nexp.laz.bond).th = n.th := rfl
  rw [hthe, eth] at ee
  simp only [jmp0] at ee
  omega

/-- `lokS_consH` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_consHMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {fh ft : Noun}
    (hfh : ∃ x y, fh = C x y)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fh) ∨ hinted Md.env.cod p = some true)
    (Kq : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex q region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P ft) ∨ hinted Md.env.cod q = some true)
    (Jq : hinted Md.env.cod q = some true → JNewLSR (S := S) (Map := Map) Md.run q)
    (hqh : hinted Md.env.cod q = some true)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fh p) (Sq : LOKSR (S := S) (Map := Map) false lib N Md.run P ft q) :
    LOKSR (S := S) (Map := Map) false lib N Md.run P (C fh ft) (Nomm.cons p q) := by
  refine ⟨fun {sup L th region g0 g1 nex} hc hr => ?_, fun hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed
    hfl hcs hce hr => (fun ⟨a, b, c, d, e⟩ => ⟨a, b, Or.inr c, d, e⟩)
      (lokS_cons_runHMd lib Md hfh Kp Kq Jq hqh Sp Sq hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl
        hlab hnd hed hfl hcs hce hr)⟩
  have e : (Md.run sup (Nomm.cons p q) (CGoalL.next L th) region : CM Map (NextL S)) = (do
        let (hed, tel, o) ← splitL ⟨L, th⟩
        let nexh ← pastL Md.env.cod ⟨hed, jmp0 o⟩ q region
        let nex2 ← Md.run sup q (CGoalL.next tel nexh.th) region
        let nex2 ← pastL Md.env.cod nex2 p region
        let nex1 ← Md.run sup p (CGoalL.next nexh.laz nex2.th) region
        copyL nex1 nex2.laz) := (Md.cons _ _ _ _ _).trans rfl
  rw [e] at hr
  obtain ⟨⟨hed, tel, o⟩, g'', hs, hr⟩ := bind_some hr
  simp only at hr
  obtain ⟨nexh, gb, hph, hr⟩ := bind_some hr
  obtain ⟨nexq, g1', h3, hr⟩ := bind_some hr
  obtain ⟨nexq', g1'', hp2, hr⟩ := bind_some hr
  obtain ⟨nexp, g2, h4, hcp⟩ := bind_some hr
  unfold splitL at hs
  obtain ⟨o', g5, h5, hs⟩ := bind_some hs
  obtain ⟨⟨hd', tl'⟩, g6, h6, hs⟩ := bind_some hs
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hs
  have CS := clean_splitLoop h6 hc
  -- the head's goal: `hed` or the bunt of `+past`
  have ch : Clean nexh.laz.sure.ned := by
    rcases Kq with ⟨qp, -⟩ | hq
    · rw [(qp _), pure_apply] at hph
      simp only [Option.some.injEq, Prod.mk.injEq] at hph
      rw [← hph.1]; exact CS.1
    · rcases pastL_hinted hq hph with ⟨x1, -⟩ | ⟨x1, -⟩
      · rw [x1]; exact CS.1
      · rw [x1]; trivial
  have cq := Sq.clean CS.2 h3
  have cq' : Clean nexq'.laz.sure.ned := by
    rcases Kp with ⟨pp, -⟩ | hp
    · rw [(pp _), pure_apply] at hp2
      simp only [Option.some.injEq, Prod.mk.injEq] at hp2
      rw [← hp2.1]; exact cq
    · rcases pastL_hinted hp hp2 with ⟨x1, -⟩ | ⟨x1, -⟩
      · rw [x1]; exact cq
      · rw [x1]; trivial
  have cp := Sp.clean ch h4
  unfold copyL at hcp
  obtain ⟨oc, g7, h7, hcp⟩ := bind_some hcp
  obtain ⟨laz, g8, h8, hcp⟩ := bind_some hcp
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at hcp
  obtain ⟨rfl, rfl⟩ := hcp
  exact clean_copyLazyL h8 cp cq'

/-- `jNewLS_consH` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem jNewLS_consHMd (lib : Lib) {N : Needs} (Md : LCMod S Map) {p q : Nomm} {P : Noun → Prop} {fh ft : Noun}
    (hfh : ∃ x y, fh = C x y)
    (Kp : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex p region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P fh) ∨ hinted Md.env.cod p = some true)
    (Kq : ((∀ (nex : NextL S) (region : List Nat), (pastL Md.env.cod nex q region : CM Map (NextL S)) = pure nex) ∧ TotalC lib P ft) ∨ hinted Md.env.cod q = some true)
    (Jq : hinted Md.env.cod q = some true → JNewLSR (S := S) (Map := Map) Md.run q)
    (hqh : hinted Md.env.cod q = some true)
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fh p) (Sq : LOKSR (S := S) (Map := Map) false lib N Md.run P ft q) :
    JNewLSR (S := S) (Map := Map) Md.run (Nomm.cons p q) :=
  fun hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs hce hr =>
    (lokS_cons_runHMd lib Md hfh Kp Kq Jq hqh Sp Sq hcount b0 d0 hu hcl0 hcb h1 h2 hta ht hsd hsl hlab hnd hed hfl hcs
      hce hr).2.2.1

/-- `four_done_pre` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem four_done_preMd {lib : Lib} {Md : LCMod S Map} {sup : Option Nomm} {p : Nomm} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} {pk : Bool} {goal : CGoal S} (hg : SixGoal pk g0.bo goal)
    (d0 : g0.drop = false) (hu : UpBelow g0) (hcb : CondBelow g0)
    (h : Md.run sup (Nomm.n4 p) goal.toL region g0 = some (nex, g1)) :
    ∃ g' : Gen Map,
      Md.run sup p (CGoalL.next (ofSure (lazyReg (g0.re + 1))) (jmp0 g0.bo)) region g' = some (nex, g1) ∧
      Ext g0 g' ∧ GrowU g0 g' ∧ g'.cond = g0.cond ∧ g'.tags = g0.tags ∧ g'.re = g0.re + 2 ∧ g'.bo = g0.bo + 1 ∧ g'.drop = false ∧
      Fresh g' (jmp0 g0.bo) ∧
      (∀ (cf : Map (Nat × List Nat)), (∀ k, k < g'.re → HoonMap.get cf k = HoonMap.get g0.cond k) →
        ∀ k, g0.bo ≤ k → k < g'.bo → (HoonMap.get g'.blocks k).map (unproxyBlob cf) = HoonMap.get g'.blocks k) ∧
      (∀ (c : Straight Map), Agree c g0 g' → ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ)
        (gul : Noun) (st : σ) (regs : Map (Option Noun)) (t tm : Trace) (x : Noun), Inv st →
        Forall2 (FrameRel lib (ν st)) t tm → SkaModel.read (g0.re + 1) regs = some x →
        GoalSemCM lib O c gul Inv ν (Keep g0 g' goal) st regs t tm (jmp0 g0.bo) goal
          (incTone tm (Tone.zero x))) := by
  obtain ⟨fin, h, HF⟩ : ∃ fin : Termin,
      Md.run sup p (CGoalL.next (ofSure (lazyReg (g0.re + 1))) (jmp0 g0.bo)) region
        ({ g0 with re := g0.re + 1 + 1 }.emitted ⟨[], [Pole.inc (g0.re + 1) g0.re], fin⟩) = some (nex, g1) ∧
      ((goal = CGoal.done ∧ fin = Termin.don g0.re) ∨
        ∃ z o, goal = CGoal.pick z o ∧ fin = Termin.brn g0.re z o ∧ z.args = [] ∧ o.args = [] ∧
          GJ g0.bo (CGoal.pick z o : CGoal S)) := by
    cases goal with
    | done =>
      have e4 : (Md.run sup (Nomm.n4 p) (CGoalL.done : CGoalL S) region : CM Map (NextL S)) = (do
          let pro ← re
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩
          Md.run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region) := by
        exact (Md.n4 _ _ _ _).trans rfl
      simp only [CGoal.toL] at h
      rw [e4] at h
      simp only [bind_apply, re_apply, emit_apply, Option.bind_some] at h
      exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    | pick z o =>
      have e4 : (Md.run sup (Nomm.n4 p) (CGoalL.pick z o : CGoalL S) region : CM Map (NextL S)) = (do
          let pro ← re
          let arg ← re
          let o' ← emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩
          Md.run sup p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region) := by
        exact (Md.n4 _ _ _ _).trans rfl
      simp only [CGoal.toL] at h
      rw [e4] at h
      simp only [bind_apply, re_apply, emit_apply, Option.bind_some] at h
      exact ⟨_, h, Or.inr ⟨z, o, rfl, rfl, hg.2.1, hg.2.2.1, hg.2.2.2⟩⟩
    | next _ _ => exact hg.elim
  have fi : ∀ P : Nat → Prop, P g0.re → FinIn P fin := fun P hP => by
    rcases HF with ⟨-, rfl⟩ | ⟨z, o, -, rfl, hz, ho, -⟩
    · exact hP
    · exact ⟨hP, fun x hx => by simp [hz] at hx, fun x hx => by simp [ho] at hx⟩
  have GU := ((grow_reg g0 (g0.re + 1 + 1)).trans (grow_emit (g := { g0 with re := g0.re + 1 + 1 })
    (b := ⟨[], [Pole.inc (g0.re + 1) g0.re], fin⟩) (by
      rcases HF with ⟨-, rfl⟩ | ⟨z, o, -, rfl, -, -, hj⟩
      · exact jumpsBelow_nil rfl _
      · exact jumpsBelow_two rfl hj.1 hj.2))).toU hu
  refine ⟨_, h, (ext_re _).trans ((ext_re _).trans (ext_emit _ _)), GU, rfl, rfl, by simp [emitted_re], by simp [emitted_bo],
    by simpa [emitted_drop] using d0, fresh_emitted (by simpa using d0) rfl rfl,
    fix_of_keeps (gs := g0) rfl ((keepsA_reg _ g0 _ (by romega)).trans (keepsA_emitted d0 (blobIn_one
      (fun x hx => by
        simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        <;> exact condBelow_none hcb (by romega)) (fi _ (condBelow_none hcb (by romega))))))
      ((keeps_reg g0 _ (by romega)).trans (keeps_emitted d0 (blobIn_one
      (fun x hx => by
        simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        <;> romega) (fi _ (by romega))))), ?_⟩
  intro c hc σ Inv ν O gul st regs t tm x hI htr hx
  have hb := emitted_get' (by simpa using d0) (hc _ (by simp) (by simp [emitted_bo]))
  have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st) regs t _ _ hb
  cases x with
  | atom n =>
    rw [show [Pole.inc _ _] = [Pole.inc _ _] ++ [] from rfl, runs_inc hx] at hj
    simp only [incTone]
    rcases HF with ⟨rfl, rfl⟩ | ⟨z, o, rfl, rfl, -, -, -⟩
    · refine ⟨Tone.zero (A (n + 1)), st, hI, Needs.le_refl _, ?_, ToneRel.zero _⟩
      rw [hj]; simp [execBlob_don', read_store_eq]
    · rw [execBlob_brn, read_store_eq, Option.bind_some] at hj
      have hK : ∀ y, Keep g0 ({ g0 with re := g0.re + 1 + 1 }.emitted
          ⟨[], [Pole.inc (g0.re + 1) g0.re], Termin.brn g0.re z o⟩) (CGoal.pick z o : CGoal S) y →
          SkaModel.read y (store g0.re (A (n + 1)) regs) = SkaModel.read y regs := fun y hy =>
        read_store_ne (by rcases hy.1 with e | e <;> (try simp only [emitted_re] at e) <;> omega) _ _
      have n0 : A (n + 1) ≠ A 0 := fun e => by simp [A] at e
      refine ⟨fun e => absurd e n0, fun e => ⟨st, _, hI, Needs.le_refl _, trivial, hK, ?_⟩,
        fun e0 e1 => ⟨Tone.two t, st, hI, Needs.le_refl _, ?_, ToneRel.two htr⟩⟩
      · rw [hj, if_neg n0, if_pos e]
      · rw [hj, if_neg e0, if_neg e1]
  | cell u v =>
    rw [show [Pole.inc _ _] = [Pole.inc _ _] ++ [] from rfl, crashes_inc hx] at hj
    simp only [incTone]
    rcases HF with ⟨rfl, rfl⟩ | ⟨z, o, rfl, rfl, -, -, -⟩ <;>
      exact ⟨Tone.two t, st, hI, Needs.le_refl _, hj, ToneRel.two htr⟩

/-- `four_doneB` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem four_doneBMd (lib : Lib) {N : Needs} {p : Nomm} {Md : LCMod S Map} {P : Noun → Prop} {f fb : Noun}
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) (M : MinkC4 lib P f fb) {sup : Option Nomm}
    {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} (hcount : sixCount p ≤ 255) (b0 : 1 ≤ g0.bo)
    (d0 : g0.drop = false) (hu : UpBelow g0) (hcl0 : Clear g0) (hcb : CondBelow g0)
    (h : Md.run sup (Nomm.n4 p) CGoalL.done region g0 = some (nex, g1)) :
    DoneOK lib N P f g0 g1 nex := by
  obtain ⟨g', h, E, GU, hc, -, hre, hbo, hd, hfr, hfix, hblk⟩ := four_done_preMd (goal := CGoal.done) rfl d0 hu hcb h
  have e0 : ∀ a : Nat, entries (ofSure (lazyReg a : Sure S)) = [] := fun a => entries_ofSure _
  obtain ⟨⟨Qp, Rp⟩, pne, -, pfl, pec⟩ := Sp.run (L := ofSure (lazyReg _)) (th := jmp0 _) (Or.inr (e0 _)) hcount
    (by omega) hd (GU.up hu) (hcl0.growU GU) (CondFresh.below (condFresh_of_eq (by omega) hc) hcb)
    (by simp only [jmp0]; omega) (by simp only [jmp0]; omega) rfl (by rw [e0]; simp) trivial
    (fun r hr => by
      simp only [lazyReg, ofSure, NMem] at hr; subst hr
      exact ⟨by omega, by rw [hc]; exact condBelow_none hcb (by omega)⟩)
    (fun e he => by rw [e0] at he; cases he) (by rw [e0]; simp) (fun e he => by rw [e0] at he; cases he)
    (flat_ofSure _) trivial (fun e he => by rw [e0] at he; cases he) h
  have RG := Rp.toRunOKLB.toGB (fun r hr => by
    simp only [lazyReg, NMem] at hr; subst hr; omega)
  refine ⟨?_, pne, pfl, Sp.clean (L := ofSure (lazyReg _)) trivial h, pec⟩
  exact unaryGB_ok M E GU hc ⟨Nat.le_succ _, by omega⟩ (by omega) hfr RG hfix hblk

/-- `three_done_pre` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem three_done_preMd {lib : Lib} {Md : LCMod S Map} {sup : Option Nomm} {p : Nomm} {region : List Nat}
    {g0 g1 : Gen Map} {nex : NextL S} {pk : Bool} {goal : CGoal S} (hg : SixGoal pk g0.bo goal) (b0 : 1 ≤ g0.bo)
    (d0 : g0.drop = false) (hu : UpBelow g0)
    (hcb : CondBelow g0) (h : Md.run sup (Nomm.n3 p) goal.toL region g0 = some (nex, g1)) :
    ∃ (g' : Gen Map) (a o : Nat),
      Md.run sup p (CGoalL.next (ofSure (lazyReg a)) (jmp0 o)) region g' = some (nex, g1) ∧
      Ext g0 g' ∧ GrowU g0 g' ∧ g'.cond = g0.cond ∧ g'.tags = g0.tags ∧ (g0.re ≤ a ∧ a < g'.re) ∧ g0.bo ≤ o ∧
      o < g'.bo ∧
      g'.drop = false ∧ Fresh g' (jmp0 o) ∧
      (∀ (cf : Map (Nat × List Nat)), (∀ k, k < g'.re → HoonMap.get cf k = HoonMap.get g0.cond k) →
        ∀ k, g0.bo ≤ k → k < g'.bo → (HoonMap.get g'.blocks k).map (unproxyBlob cf) = HoonMap.get g'.blocks k) ∧
      (∀ (c : Straight Map), Agree c g0 g' → ∀ (σ : Type) (Inv : σ → Prop) (ν : σ → Needs) (O : Oracle σ)
        (gul : Noun) (st : σ) (regs : Map (Option Noun)) (t tm : Trace) (x : Noun), Inv st →
        Forall2 (FrameRel lib (ν st)) t tm → SkaModel.read a regs = some x →
        GoalSemCM lib O c gul Inv ν (Keep g0 g' goal) st regs t tm (jmp0 o) goal
          (wutTone (Tone.zero x))) := by
  cases goal with
  | next _ _ => exact hg.elim
  | pick z o =>
    have e3 : (Md.run sup (Nomm.n3 p) (CGoalL.pick z o : CGoalL S) region : CM Map (NextL S)) = (do
        let r ← re
        let oc ← emit ⟨[], [], Termin.clq r z o⟩
        Md.run sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region) := by
      exact (Md.n3 _ _ _ _).trans rfl
    simp only [CGoal.toL] at h
    rw [e3] at h
    simp only [bind_apply, re_apply, emit_apply, Option.bind_some] at h
    have jz : ∀ P : Nat → Prop, JmpIn P z := fun P x hx => by simp [hg.2.1] at hx
    have jo : ∀ P : Nat → Prop, JmpIn P o := fun P x hx => by simp [hg.2.2.1] at hx
    have G : Grow g0 ({ g0 with re := g0.re + 1 }.emitted ⟨[], [], Termin.clq g0.re z o⟩) :=
      (grow_re _).trans (grow_emit (jumpsBelow_two rfl hg.2.2.2.1 hg.2.2.2.2))
    refine ⟨_, g0.re, g0.bo, h, (ext_re _).trans (ext_emit _ _), G.toU hu, rfl, rfl, ⟨Nat.le_refl _, by simp [emitted_re]⟩,
      Nat.le_refl _, by simp [emitted_bo], by simpa [emitted_drop] using d0, fresh_emitted (by simpa using d0) rfl rfl,
      fix_of_keeps (gs := g0) rfl ((keepsA_reg _ g0 _ (Nat.le_succ _)).trans (keepsA_emitted d0
        (blobIn_fin ⟨condBelow_none hcb (Nat.le_refl _), jz _, jo _⟩)))
        ((keeps_reg g0 _ (Nat.le_succ _)).trans (keeps_emitted d0 (blobIn_fin ⟨Nat.lt_succ_self _, jz _, jo _⟩))), ?_⟩
    intro c hc σ Inv ν O gul st regs t tm x hI htr hx
    have hb := emitted_get' (by simpa using d0) (hc _ (by simp) (by simp [emitted_bo]))
    have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st) regs t _ _ hb
    rw [execBlob_clq, hx, Option.bind_some] at hj
    cases x with
    | atom n =>
      exact ⟨fun e => by simp [wut] at e, fun _ => ⟨st, regs, hI, Needs.le_refl _, trivial, fun _ _ => rfl, hj⟩,
        fun _ e1 => absurd rfl e1⟩
    | cell u v =>
      exact ⟨fun _ => ⟨st, regs, hI, Needs.le_refl _, trivial, fun _ _ => rfl, hj⟩, fun e => by simp [wut] at e,
        fun e0 _ => absurd rfl e0⟩
  | done =>
    simp only [CGoal.toL] at h
    have e3 : (Md.run sup (Nomm.n3 p) (CGoalL.done : CGoalL S) region : CM Map (NextL S)) = (do
        let (o0, o1) ← doneBlocks
        let r ← re
        let oc ← emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩
        Md.run sup p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region) := by
      exact (Md.n3 _ _ _ _).trans rfl
    rw [e3] at h
    obtain ⟨⟨o0, o1⟩, g2, h2, h⟩ := bind_some h
    have B := doneBlocks_down h2 b0
    obtain ⟨D, er, eb, rfl, rfl, DB⟩ := doneBlocks_ok h2
    simp only [bind_apply, re_apply, emit_apply, Option.bind_some] at h
    have d2 : g2.drop = false := D.2.2.1.trans d0
    have G : Grow g0 ({ g2 with re := g2.re + 1 }.emitted ⟨[], [], Termin.clq g2.re (jmp0 g0.bo) (jmp0 (g0.bo + 1))⟩) :=
      B.1.trans ((grow_re _).trans (grow_emit (jumpsBelow_two rfl B.2.1 B.2.2)))
    refine ⟨_, g2.re, g2.bo, h, D.trans ((ext_re _).trans (ext_emit _ _)), G.toU hu, kc_doneBlocks.keep g0 _ g2 h2,
      kt_doneBlocks.keep g0 _ g2 h2,
      ⟨by omega, by simp [emitted_re]⟩, by omega, by simp [emitted_bo], by simpa [emitted_drop] using d2,
      fresh_emitted (by simpa using d2) rfl rfl,
      fix_of_keeps (gs := g0) rfl ((keepsA_doneBlocks d0 (fun r hr => condBelow_none hcb hr) h2).trans
        ((keepsA_reg _ g2 _ (Nat.le_succ _)).trans (keepsA_emitted d2
          (blobIn_fin ⟨condBelow_none hcb D.1, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩))))
        ((keeps_doneBlocks d0 h2).trans ((keeps_reg g2 _ (Nat.le_succ _)).trans (keeps_emitted d2
          (blobIn_fin ⟨Nat.lt_succ_self _, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩)))), ?_⟩
    intro c hc σ Inv ν O gul st regs t tm x hI htr hx
    have hb := emitted_get' (by simpa using d2) (hc _ (by show g0.bo ≤ g2.bo; omega) (by simp [emitted_bo]))
    have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st) regs t _ _ hb
    rw [execBlob_clq, hx, Option.bind_some] at hj
    have DB' := DB c d0 (hc.left D ((ext_re _).trans (ext_emit _ _))) lib σ O st regs t gul
    cases x with
    | atom n => exact ⟨Tone.zero (A 1), st, hI, Needs.le_refl _, hj.trans DB'.2, ToneRel.zero _⟩
    | cell u v => exact ⟨Tone.zero (A 0), st, hI, Needs.le_refl _, hj.trans DB'.1, ToneRel.zero _⟩

/-- `three_doneB` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem three_doneBMd (lib : Lib) {N : Needs} {p : Nomm} {Md : LCMod S Map} {P : Noun → Prop} {f fb : Noun}
    (Sp : LOKSFR (S := S) (Map := Map) lib N Md.run P fb p) (M : MinkC3 lib P f fb) {sup : Option Nomm}
    {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S} (hcount : sixCount p ≤ 255) (b0 : 1 ≤ g0.bo)
    (d0 : g0.drop = false) (hu : UpBelow g0) (hcl0 : Clear g0) (hcb : CondBelow g0)
    (h : Md.run sup (Nomm.n3 p) CGoalL.done region g0 = some (nex, g1)) :
    DoneOK lib N P f g0 g1 nex := by
  obtain ⟨g', a, o, h, E, GU, hc, -, ha, ho0, ho, hd, hfr, hfix, hblk⟩ := three_done_preMd (goal := CGoal.done) rfl b0 d0 hu hcb h
  have e0 : ∀ a : Nat, entries (ofSure (lazyReg a : Sure S)) = [] := fun a => entries_ofSure _
  obtain ⟨⟨Qp, Rp⟩, pne, -, pfl, pec⟩ := Sp.run (L := ofSure (lazyReg _)) (th := jmp0 _) (Or.inr (e0 _)) hcount
    (by omega) hd (GU.up hu) (hcl0.growU GU) (CondFresh.below (condFresh_of_eq E.1 hc) hcb)
    (by simp only [jmp0]; omega) (by simp only [jmp0]; omega) rfl (by rw [e0]; simp) trivial
    (fun r hr => by
      simp only [lazyReg, ofSure, NMem] at hr; subst hr
      exact ⟨ha.2, by rw [hc]; exact condBelow_none hcb ha.1⟩)
    (fun e he => by rw [e0] at he; cases he) (by rw [e0]; simp) (fun e he => by rw [e0] at he; cases he)
    (flat_ofSure _) trivial (fun e he => by rw [e0] at he; cases he) h
  have RG := Rp.toRunOKLB.toGB (fun r hr => by
    simp only [lazyReg, NMem] at hr; subst hr; exact ha.2)
  refine ⟨?_, pne, pfl, Sp.clean (L := ofSure (lazyReg _)) trivial h, pec⟩
  exact unaryGTB_ok (T := fun _ => wutTone) wutTone_keep M.fwd M.bwd E GU hc ha ho hfr RG hfix hblk

/-- `lokS_doneF` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem lokS_doneFMd {lib : Lib} {N : Needs} {Md : LCMod S Map} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : LOKSFR (S := S) (Map := Map) lib N Md.run P f nm) (hcount : sixCount nm ≤ 255)
    {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0) (hcl : Clear g0) (hcb : CondBelow g0)
    (hr : Md.run sup nm (CGoalL.next (ofSure (lazyReg g0.re)) (jmp0 g0.bo)) region
        ({ g0 with re := g0.re + 1 }.emitted ⟨[], [], Termin.don g0.re⟩) = some (nex, g1)) :
    DoneOK lib N P f g0 g1 nex := by
  have e0 : entries (ofSure (lazyReg g0.re : Sure S)) = [] := entries_ofSure _
  have G1 : GrowU ({ g0 with re := g0.re + 1 } : Gen Map) ({ g0 with re := g0.re + 1 }.emitted ⟨[], [], Termin.don g0.re⟩) :=
    growU_emit (g := { g0 with re := g0.re + 1 }) (b := ⟨[], [], Termin.don g0.re⟩)
      (fun j hj => by simp [finJumps] at hj) hu
  obtain ⟨⟨Q, RS⟩, hne, -, hfl, hec⟩ := H.run (sup := sup) (L := ofSure (lazyReg g0.re)) (th := jmp0 g0.bo)
    (region := region) (Or.inr e0) hcount
    (by simp only [Gen.emitted]; omega) (by simp only [Gen.emitted]; exact d0) (G1.up hu)
    (Clear.growU (g := ({ g0 with re := g0.re + 1 } : Gen Map)) hcl G1)
    (fun k hk => by have := hcb k hk; simp only [Gen.emitted] at this ⊢; omega)
    b0 (by simp only [jmp0, Gen.emitted]; omega) rfl (by rw [e0]; simp) trivial
    (fun x hx => by
      simp only [lazyReg, ofSure, NMem] at hx; subst hx
      exact ⟨by simp only [Gen.emitted]; omega, condBelow_none hcb (Nat.le_refl _)⟩)
    (fun e he => by rw [e0] at he; cases he) (by rw [e0]; simp) (fun e he => by rw [e0] at he; cases he)
    (flat_ofSure _) trivial (fun e he => by rw [e0] at he; cases he) hr
  have hb : HoonMap.get g1.blocks g0.bo = some ⟨[], [], Termin.don g0.re⟩ := by
    rw [RS.keep _ (by simp only [Gen.emitted]; omega) (by rw [e0]; simp)]
    simp only [Gen.emitted, d0, Bool.false_eq_true, ↓reduceIte, HoonMap.get_put]
  have RG := RS.toRunOKLB.toGB (fun r hr => by
    simp only [lazyReg, NMem] at hr; subst hr; simp only [Gen.emitted]; omega)
  exact ⟨runOKGB_done hu hcb hb RG, hne, hfl, H.clean (L := ofSure (lazyReg g0.re)) trivial hr, hec⟩

/-- `done_of_lokSF` over any model of the run (generated by `tools/gen/lokr.py`). -/
theorem done_of_lokSFMd {lib : Lib} {N : Needs} {Md : LCMod S Map} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (H : LOKSFR (S := S) (Map := Map) lib N Md.run P f nm) (hcount : sixCount nm ≤ 255)
    (hs : (∃ p q, nm = Nomm.cons p q) ∨ (∃ p q, nm = Nomm.n2 p q Option.none) ∨ (∃ ax, 1 ≤ ax ∧ nm = Nomm.n0 ax))
    {sup : Option Nomm} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S}
    (b0 : 1 ≤ g0.bo) (d0 : g0.drop = false) (hu : UpBelow g0) (hcl : Clear g0) (hcb : CondBelow g0)
    (hr : Md.run sup nm CGoalL.done region g0 = some (nex, g1)) : DoneOK lib N P f g0 g1 nex := by
  rw [runMd_done_next Md sup hs region g0] at hr
  exact lokS_doneFMd H hcount b0 d0 hu hcl hcb hr

end Comp
end SkaModel
end Formalization
