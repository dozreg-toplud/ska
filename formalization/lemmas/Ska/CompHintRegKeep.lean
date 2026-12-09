import lemmas.Ska.CompHintRegOps

/-!
# Kept static hints and quiet dynamic tags in `RegGBT` (README Gaps 24.18)

* `RunOKGBT.minkAs`, `RunOKGBT.quietFront`, `RunOKGBT.quietGoal`: instances
  of `RunOKGBQ.minkAs` (`CompHintTop.lean`), `RunOKGBQ.quietFront`,
  `RunOKGBQ.quietGoal` (`CompHintKeep.lean`) for `RunOKGBT`.
* The quiet kept dynamic tags (`%slog`, `%xray`: not `stopTag`): `+mink`
  of the hint, `FrameOKQ`, `frameOKQ_goes`.  The kept static hint and the
  quiet kept dynamic tag in `RegGBT` (`regGBT_n11sKept`,
  `regGBT_n11dQuiet`) are instances of their `SurGBT` versions
  (CompHintSurKeep.lean).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- (`RunOKGBQ.minkAs` for `RunOKGBT`.) -/
theorem RunOKGBT.minkAs {lib : Lib} {N : Needs} {P : Noun → Prop} {f f' : Noun} {goal : CGoal S}
    {g0 g1 : Gen Map} {nex : NextL S} (M : MinkAs lib f' f) (R : RunOKGBT lib N P f goal g0 g1 nex) :
    RunOKGBT lib N P f' goal g0 g1 nex :=
  RunOKGBQ.minkAs M R

section Blocks
variable {lib : Lib} {N : Needs} {P : Noun → Prop} {f : Noun}

/-- (`RunOKGBQ.quietFront` for `RunOKGBT`.) -/
theorem RunOKGBT.quietFront {goal : CGoal S} {g0 g1 : Gen Map} {nex : NextL S}
    (R : RunOKGBT lib N P f goal g0 g1 nex) {p : Pole} (hp : QuietP p) (hta : nex.th.args = [])
    (d1 : g1.drop = false) (u1 : UpBelow g1) :
    RunOKGBT lib N P f goal g0 (g1.emitted ⟨[], [p], Termin.hop nex.th⟩) ⟨nex.laz, jmp0 g1.bo⟩ :=
  RunOKGBQ.quietFront R hp hta d1 u1

/-- (`RunOKGBQ.quietGoal` for `RunOKGBT`.) -/
theorem RunOKGBT.quietGoal {sur : Sure S} {th : Jmp} {g g' : Gen Map} {nex : NextL S} {p : Pole} (hp : QuietP p)
    (hu : UpBelow g) (d : g.drop = false) (h1 : 1 ≤ th.there) (h2 : th.there < g.bo) (hta : th.args = [])
    (R : RunOKGBT lib N P f (CGoal.next sur (jmp0 g.bo)) (g.emitted ⟨[], [p], Termin.hop th⟩) g' nex) :
    RunOKGBT lib N P f (CGoal.next sur th) g g' nex :=
  RunOKGBQ.quietGoal hp hu d h1 h2 hta R

end Blocks

/-! ## Kept dynamic tags that push nothing (`%slog`, `%xray`: not `stopTag`) -/

section QuietExec
variable {lib : Lib} {σ : Type} {O : Oracle σ} {c : Straight Map} {gul : Noun}
  {Inv : σ → Prop} {ν : σ → Needs}

theorem minkF_n11d_quiet (lib : Lib) (gul : Noun) (n : Nat) (tm : Trace) (s : Noun) {tag : Nat}
    (hst : stopTag tag = false) (fh f : Noun) :
    minkF lib gul (n + 1) tm s (n3 (A 11) (C (A tag) fh) f) =
      tbind (minkF lib gul n tm s fh) fun _ => minkF lib gul n tm s f := by
  rw [minkF_n11d_any]; simp only [hst, Bool.false_eq_true, if_false, tbind_zero_id]

theorem mink_n11d_quiet {lib : Lib} {gul : Noun} {tm : Trace} {s : Noun} {tag : Nat} (hst : stopTag tag = false)
    {fh f : Noun} {v : Noun} {r : Tone} (hh : Mink lib gul tm s fh (Tone.zero v))
    (hf : Mink lib gul tm s f r) : Mink lib gul tm s (n3 (A 11) (C (A tag) fh) f) r := by
  obtain ⟨n1, e1⟩ := hh
  obtain ⟨n2, e2⟩ := hf
  refine ⟨max n1 n2 + 1, ?_⟩
  rw [minkF_n11d_quiet lib gul _ tm s hst, minkF_le lib gul (Nat.le_max_left n1 n2) _ _ _ _ e1]
  exact minkF_le lib gul (Nat.le_max_right n1 n2) _ _ _ _ e2

theorem mink_n11d_clueQ {lib : Lib} {gul : Noun} {tm : Trace} {s : Noun} {tag : Nat} (hst : stopTag tag = false)
    {fh f : Noun} {r : Tone} (hh : Mink lib gul tm s fh r) (hr : ∀ q, r ≠ Tone.zero q) :
    Mink lib gul tm s (n3 (A 11) (C (A tag) fh) f) r := by
  obtain ⟨n1, e1⟩ := hh
  refine ⟨n1 + 1, ?_⟩
  rw [minkF_n11d_quiet lib gul _ tm s hst, e1]
  rcases r with q | b | tr
  · exact absurd rfl (hr q)
  · rfl
  · rfl

/-- The blocks of a kept dynamic tag that is not `stopTag`. -/
def FrameOKQ (c : Straight Map) (tag toke : Nat) (body : Noun) (prol o epil : Nat) (th : Jmp) : Prop :=
  stopTag tag = false ∧
  HoonMap.get c.blocks prol = some ⟨[], [Pole.hdp tag toke body], Termin.hop (jmp0 o)⟩ ∧
  HoonMap.get c.blocks epil = some ⟨[], [Pole.hde tag toke body], Termin.hop th⟩

/-- **The quiet frame**: the prologue and the epilogue are hops at the same
trace (`goJ_hdp_quiet`, `goJ_hde_quiet`). -/
theorem frameOKQ_goes {tag toke : Nat} {body : Noun} {prol o epil : Nat} {th : Jmp}
    (F : FrameOKQ c tag toke body prol o epil th) {sur : Sure S} {K : Nat → Prop} {st : σ}
    {regs : Map (Option Noun)} {t tm : Trace} {r : Tone}
    (G : GoalSemCM lib O c gul Inv ν K st regs t tm (jmp0 o) (CGoal.next sur (jmp0 epil)) r) :
    GoalSemCM lib O c gul Inv ν K st regs t tm (jmp0 prol) (CGoal.next sur th) r :=
  goalSemCM_of_goJ (goJ_hdp_quiet F.1 F.2.1 st regs t)
    (goalSemCM_next_hop (fun st' regs' => goJ_hde_quiet F.1 F.2.2 st' regs' t) G)

end QuietExec

end Comp
end SkaModel
end Formalization
