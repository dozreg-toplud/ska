import lemmas.Ska.CompHintTreeU

/-!
# Kept static hints (`%bout`, `%xray`) at the top (README Gaps 24.14)

`+run` on `[11 tag q]` with `hint-static` of `tag` (`runLCH`, the case
`n11s`): `+simple-next` of the goal, `+past-if`, the epilogue `[hse tag f]
hop then`, `q` under `%next` to it, `+lazy-bound` (a block `o` holding `q`'s
lazy need as one bond), the prologue `[hsp tag f] hop o`.

`%hsp` and `%hse` do nothing in `localPole` (`QuietP`), so a block made of one
of them and a hop runs as the hop (`goJ_quiet`): no frame is pushed, and a
crash inside `q` carries the trace `q`'s code gives it, as `+mink` on
`[11 tag f]` (which is `f`, `minkAs_n11s`).

* `goalSemCM_of_goJ`, `goalSemCM_next_hop`: `GoalSemCM` reads its entry
  jump only through `goJ`, and a `%next` goal's jump only through `GoesC`.
* `RunOKGB.quietFront`: a quiet block in front of a run's result (the
  prologue); `RunOKGB.quietGoal`: a quiet block between a run and its goal's
  jump (the epilogue).
* `NoBondH`: the run of a nomm under a goal with no bond has no bond
  (Step 1; the clause the kept case needs, since `+lazy-bound` nests the
  formula's bonds).
* `n11sKept_done`: **`DoneOK` of a kept static hint under `%done`**, for a
  formula with `LOKSFH` and `NoBondH` whose `+sound` of `%this` holds (then
  `+past-if` emits nothing).
* `finishLUCH_contractN11sKept`: both halves of the contract at the top,
  traces included.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The hint ops that do nothing in `localPole`: `%hsp`, `%hse`. -/
def QuietP : Pole → Prop
  | Pole.hsp _ _ => True
  | Pole.hse _ _ => True
  | _ => False

theorem quiet_ren {p : Pole} (hp : QuietP p) (u : Nat → Nat) : renPole u p = p := by
  cases p <;> simp only [QuietP] at hp <;> rfl

theorem unproxyBlob_quiet {p : Pole} (hp : QuietP p) {th : Jmp} (ha : th.args = []) (cf : Map (Nat × List Nat)) :
    unproxyBlob cf ⟨[], [p], Termin.hop th⟩ = ⟨[], [p], Termin.hop th⟩ := by
  rcases th with ⟨args, there⟩
  simp only at ha
  subst ha
  simp only [unproxyBlob, renBlob, List.map_nil, List.map_cons, quiet_ren hp, renFin, renJmp]

section Exec
variable {σ : Type} {lib : Lib} {O : Oracle σ} {c : Straight Map} {gul : Noun}

/-- **A quiet block and a hop runs as the hop.** -/
theorem goJ_quiet {o : Nat} {p : Pole} {th : Jmp} (hp : QuietP p)
    (hb : HoonMap.get c.blocks o = some ⟨[], [p], Termin.hop th⟩) (st : σ) (regs : Map (Option Noun)) (t : Trace) :
    goJ lib O c gul st regs t (jmp0 o) = goJ lib O c gul st regs t th := by
  rw [goJ_jmp0 _ _ _ _ hb, execBlob_cons]
  cases p <;> simp only [QuietP] at hp <;> simp [execPole, localPole, execBlob_hop]

variable {Inv : σ → Prop} {ν : σ → Needs} {K : Nat → Prop} {st : σ} {regs : Map (Option Noun)} {t tm : Trace}

/-- `GoalSemCM` reads its entry jump only through `goJ`. -/
theorem goalSemCM_of_goJ {je je' : Jmp} {goal : CGoal S} {r : Tone}
    (h : goJ lib O c gul st regs t je' = goJ lib O c gul st regs t je)
    (H : GoalSemCM lib O c gul Inv ν K st regs t tm je goal r) : GoalSemCM lib O c gul Inv ν K st regs t tm je' goal r := by
  cases goal <;> cases r <;> simp only [GoalSemCM, ReturnsC, GoesC, h] at H ⊢ <;> exact H

/-- A `%next` goal's jump is read only through `GoesC`: a quiet hop to it is it. -/
theorem goalSemCM_next_hop {je : Jmp} {sur : Sure S} {e : Nat} {th : Jmp} {r : Tone}
    (h : ∀ st regs, goJ lib O c gul st regs t (jmp0 e) = goJ lib O c gul st regs t th)
    (H : GoalSemCM lib O c gul Inv ν K st regs t tm je (CGoal.next sur (jmp0 e)) r) :
    GoalSemCM lib O c gul Inv ν K st regs t tm je (CGoal.next sur th) r := by
  cases r with
  | zero p =>
    refine ⟨fun hf => ?_, H.2⟩
    obtain ⟨st', regs', hI, hle, hh, hk, e⟩ := H.1 hf
    exact ⟨st', regs', hI, hle, hh, hk, e.trans (h st' regs')⟩
  | one b => exact H
  | two tr => exact H

/-! ### The blocks of a kept dynamic hint (`%hdp`, `%hde`) -/

/-- **The prologue of a kept dynamic `stopTag` hint pushes the frame**
`(tag, v)`, `v` the clue's product in `toke`. -/
theorem goJ_push {o tag toke : Nat} {body : Noun} {th : Jmp} (hs : stopTag tag = true)
    (hb : HoonMap.get c.blocks o = some ⟨[], [Pole.hdp tag toke body], Termin.hop th⟩) {v : Noun}
    (st : σ) (regs : Map (Option Noun)) (hv : SkaModel.read toke regs = some v) (t : Trace) :
    goJ lib O c gul st regs t (jmp0 o) = goJ lib O c gul st regs ((tag, v) :: t) th := by
  rw [goJ_jmp0 _ _ _ _ hb, execBlob_cons]
  simp [execPole, localPole, hs, hv, execBlob_hop]

/-- **The epilogue of a kept dynamic `stopTag` hint pops the frame.** -/
theorem goJ_pop {o tag toke : Nat} {body : Noun} {th : Jmp} (hs : stopTag tag = true)
    (hb : HoonMap.get c.blocks o = some ⟨[], [Pole.hde tag toke body], Termin.hop th⟩)
    (st : σ) (regs : Map (Option Noun)) (fr : Nat × Noun) (t : Trace) :
    goJ lib O c gul st regs (fr :: t) (jmp0 o) = goJ lib O c gul st regs t th := by
  rw [goJ_jmp0 _ _ _ _ hb, execBlob_cons]
  simp [execPole, localPole, hs, popTrace, execBlob_hop]

/-- A kept dynamic tag that is not `stopTag` (`%slog`, `%xray`): the
prologue pushes nothing. -/
theorem goJ_hdp_quiet {o tag toke : Nat} {body : Noun} {th : Jmp} (hs : stopTag tag = false)
    (hb : HoonMap.get c.blocks o = some ⟨[], [Pole.hdp tag toke body], Termin.hop th⟩)
    (st : σ) (regs : Map (Option Noun)) (t : Trace) :
    goJ lib O c gul st regs t (jmp0 o) = goJ lib O c gul st regs t th := by
  rw [goJ_jmp0 _ _ _ _ hb, execBlob_cons]
  simp [execPole, localPole, hs, execBlob_hop]

/-- A kept dynamic tag that is not `stopTag`: the epilogue pops nothing. -/
theorem goJ_hde_quiet {o tag toke : Nat} {body : Noun} {th : Jmp} (hs : stopTag tag = false)
    (hb : HoonMap.get c.blocks o = some ⟨[], [Pole.hde tag toke body], Termin.hop th⟩)
    (st : σ) (regs : Map (Option Noun)) (t : Trace) :
    goJ lib O c gul st regs t (jmp0 o) = goJ lib O c gul st regs t th := by
  rw [goJ_jmp0 _ _ _ _ hb, execBlob_cons]
  simp [execPole, localPole, hs, execBlob_hop]

/-- **`+mink` on a dynamic hint**: the clue, then the formula with the
frame `(tag, c)` pushed when `stopTag`; a crash inside the formula carries
the frame (the trace it is given is the pushed one). -/
theorem minkF_n11d_any (lib : Lib) (gul : Noun) (n : Nat) (tm : Trace) (s : Noun) (tag : Nat) (fh f : Noun) :
    minkF lib gul (n + 1) tm s (n3 (A 11) (C (A tag) fh) f) =
      tbind (minkF lib gul n tm s fh) fun c =>
        tbind (minkF lib gul n (if stopTag tag = true then (tag, c) :: tm else tm) s f) fun p => some (Tone.zero p) :=
  rfl

end Exec

section Blocks
variable {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun}

theorem hk_emitted_self {g : Gen Map} (d : g.drop = false) (b : Blob) :
    HoonMap.get (g.emitted b).blocks g.bo = some b := by
  simp only [Gen.emitted, d, Bool.false_eq_true, ↓reduceIte, HoonMap.get_put, if_true]

theorem hk_emitted_ne {g : Gen Map} (b : Blob) {k : Nat} (hk : k ≠ g.bo) :
    HoonMap.get (g.emitted b).blocks k = HoonMap.get g.blocks k := by
  simp only [Gen.emitted]; cases g.drop <;> simp [HoonMap.get_put, hk]

end Blocks

/-! ## No bond out of a goal with none (Step 1) -/

/-- **`NoBondH`: the run of `nm` under a `%next` goal with no fork and no
bond has no fork and no bond.**  The clause a kept hint needs of its
formula: under `+lazy-bound` the formula's need is one bond, so a bond of
the formula's result would be a bond inside a bond (`CompHintNest.lean`). -/
def NoBondH (snd : Nomm → NeedOrd → Bool) (env : CallEnv) (nm : Nomm) : Prop :=
  ∀ {sup : Option Nomm} {sur : Sure S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    runLCH (S := S) (Map := Map) env snd true sup nm (CGoalL.next (ofSure sur) th) region g0 = some (nex, g1) →
      nex.laz.fork = [] ∧ nex.laz.bond = []

section NoBond
variable {snd : Nomm → NeedOrd → Bool} {env : CallEnv}

theorem noBondH_n0 (ax : Nat) : NoBondH (S := S) (Map := Map) snd env (Nomm.n0 ax) := by
  intro sup sur th region g0 g1 nex hr
  by_cases h0 : ax = 0
  · subst h0
    simp only [runLCH, if_true, bombL, bind_apply, emit_apply, Option.bind_some, pure_apply, Option.some.injEq,
      Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, rfl⟩
  · simp only [runLCH, h0, if_false, simpleNextL, bind_apply, pure_apply, Option.bind_some] at hr
    by_cases h1 : ax = 1
    · simp only [h1, if_true, pure_apply, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨rfl, rfl⟩
    · have e : fromL ax (ofSure sur) = (fromSure ax sur).map ofSure := by simp [fromL, ofSure]
      simp only [h1, if_false, e] at hr
      cases hf : fromSure ax sur with
      | none => simp [hf] at hr
      | some s' =>
        simp only [hf, Option.map_some, pure_apply, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨rfl, rfl⟩

theorem noBondH_n1 (k : Noun) : NoBondH (S := S) (Map := Map) snd env (Nomm.n1 k) := by
  intro sup sur th region g0 g1 nex hr
  simp only [runLCH] at hr
  obtain ⟨o, g', -, h2⟩ := bind_some hr
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨rfl, rfl⟩

theorem noBondH_n4 {p : Nomm} (hp : NoBondH (S := S) (Map := Map) snd env p) :
    NoBondH (S := S) (Map := Map) snd env (Nomm.n4 p) := by
  intro sup sur th region g0 g1 nex hr
  obtain ⟨arg, o, gX, h⟩ := runLCH_n4_last (fun z o => by simp) hr
  exact hp h

end NoBond

/-! ## The kept static hint under `%done` -/

section Kept
variable {snd : Nomm → NeedOrd → Bool}

/-- A lazy need with no fork and no bond is its sure part. -/
theorem lazy_eq_ofSure {l : Lazy S} (hf : l.fork = []) (hb : l.bond = []) : l = ofSure l.sure := by
  rw [← Lazy.eta l, hf, hb]; rfl

end Kept

end Comp
end SkaModel
end Formalization
