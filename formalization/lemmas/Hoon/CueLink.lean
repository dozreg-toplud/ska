import lemmas.Assembly
import lemmas.Hoon.Cue
import lemmas.Hoon.Layer2
import lemmas.StatementEval

/-!
# The leaf `CueLink` of `CueCorrect`

The pill's second layer (`layer2`, the core at `axTwo` of `core`) holds what
`+cue` reads (`cueIn_layer2`), so `cue_gate` of `Cue.lean` applies there:
slamming the gate `+cue` that `[9 axCue 0 axTwo]` pulls out of `core` on an
atom `j` gives `cue j` or crashes where `cue j` has no result
(`cueHoon_iff`).  Both directions of `Assembly.CueLink` follow
(`Assembly.cueLink`).
-/

namespace Formalization
namespace Hoon

open Nock Pill

theorem rub_at_layer2 : slot? armtab.«s15/rub».cax layer2 = some rubGateArm := by kernel_rfl

theorem cue_at_layer2 : slot? Ska.axCue layer2 = some cueGateArm := by kernel_rfl

/-- The pill's second layer holds `+cue` and everything it reads. -/
theorem cueIn_layer2 : CueIn mugF layer2 := by
  obtain ⟨ha, _, hm, _, _, _, hg, _, _, _, hdv, hmd⟩ := arith_layer1
  have hbex : BexIn layer2 := ⟨bex.arm_at, hm⟩
  have hrsh : RshIn layer2 := ⟨rsh.arm_at, hbex, hdv⟩
  have hend : EndIn layer2 := ⟨end.arm_at, hbex, hmd⟩
  exact ⟨⟨⟨met.arm_at, hrsh⟩, ⟨cut.arm_at, hend, hrsh⟩, hbex, ⟨hg, ha⟩⟩, rub_at_layer2,
    need.arm_at, by.arm_at, someIn_layer2, gorIn_morIn_layer2.1, gorIn_morIn_layer2.2⟩

/-- `[9 axCue 0 axTwo]` on the pill's core pulls the gate `+cue`. -/
theorem cue_pull :
    nock core (T3 9 (A Ska.axCue) (T2 0 (A Ska.axTwo))) = some (C cueBat (C (A 0) layer2)) := by
  have hcl : slot? Ska.axTwo core = some layer2 := core_layer2
  simp only [T3, T2, nock_op9, nock_op0, hcl, Option.bind_some, cue_at_layer2, cue_arm]

/-- `CueHoon` on the pill's core is `cue`: the Nock ends exactly when `cue`
has a result, with that result. -/
theorem cueHoon_iff (j : Nat) (cued : Noun) :
    Ska.CueHoon core (A j) cued ↔ cue j = some cued := by
  have hslam : nock (C cueBat (C (A j) layer2)) (n3 (A 9) (A 2) (slot 1)) = cue j := by
    simp only [n3, slot, nock_exec]
    exact cue_gate layer2 cueIn_layer2 j
  constructor
  · rintro ⟨gate, hg, hs⟩
    rw [← nock_eq_some_iff_spec, cue_pull] at hg
    obtain rfl := Option.some.inj hg
    obtain ⟨bat, bunt, ctx, he, hn⟩ := Ska.slam_iff_nock.1 hs
    simp only [Noun.cell.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [← hslam, hn]
  · intro h
    exact ⟨_, nock_eq_some_iff_spec.1 cue_pull,
      Ska.slam_iff_nock.2 ⟨cueBat, A 0, layer2, rfl, hslam.trans h⟩⟩

end Hoon

/-- **The leaf of `CueCorrect`, proved**: `cue` of `core/Cue.lean` and the
`+cue` of the pill's hoon.hoon agree on every atom. -/
theorem Assembly.cueLink : Assembly.CueLink := fun j cued => (Hoon.cueHoon_iff j cued).symm

/-- **`CueCorrect` of `core/Statement.lean`**, with no hypothesis. -/
theorem Assembly.cueCorrect : Ska.CueCorrect :=
  Assembly.cueCorrect_of Assembly.cueRoot Assembly.cueLink

end Formalization
