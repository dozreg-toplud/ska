import lemmas.Ska.RunShape
import lemmas.Ska.CompEnvCongr

/-! # `+run-shape` reads `+callee-need` and `+callee-sure` at the direct calls only (track M2, F1)

`runShape` (`Ska/RunShape.lean`) reads its environment `ShapeEnv` at five places: the callee's
`pure` flag, its need (`+callee-need`) and its sure need (`+callee-sure`, unless the callee is a
hot jet) at a direct call (lines 596 to 604 of the model), the need of the trap of a `%mean` (line
660), and, through `+hinted` and `+sound-far`, the flags `pure` and the nomms `cod` of the code
table.

**`runShape_congr`**: two environments with the same `jet`, `pure` and `cod` that agree on `need`
and `sure` at the direct calls of a nomm (`Comp.callInfos`) and on `need` at the traps of its
`%mean`s (`Comp.trapBells`) give the same run, at every `sup`, goal and state.  ONE induction on
the nomm; the `%6` case is `sixShape_env` (the helpers read `pure` and `cod` only).

This is the half of F1 (track M1's list) that `Hyp.kidsOnly` needs: the views of a member compile
change `need` and `sure` only.  The other half (two code tables: `pure` and `cod` where `+hinted`
and `+sound-far` read them) is the same theorem since track V2: two environments, `ShapeOn` at a
set of bells `R`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

variable {S : Type} [HoonSet S]

/-- **Two `ShapeEnv`s agree where `+run-shape` reads `jet`, `pure` and `cod`** (track V2, the second
half of F1): the hot-jet test and the flag `pure` at the bells of `R`, and `+sound` (`soundS`, that is
`+sound-far` on `cod`) at every nomm whose direct calls are in `R`.  Two code tables that agree at
the bells of `R` (and `R` closed under the calls of its nomms) give it (`soundFar_mask`). -/
structure ShapeOn (env env' : ShapeEnv) (R : Bell → Prop) : Prop where
  jet : ∀ c, R c → env.jet c = env'.jet c
  pure : ∀ c, R c → env.pure c = env'.pure c
  snd : ∀ m, (∀ i ∈ callInfos m, R i.1) → ∀ nd, soundS env m nd = soundS env' m nd

namespace ShapeOn
variable {env env' : ShapeEnv} {R : Bell → Prop} {m : Nomm}

theorem hint (H : ShapeOn env env' R) (hm : ∀ i ∈ callInfos m, R i.1) : hinted env.pure m = hinted env'.pure m :=
  hinted_congr m fun i hi => H.pure i.1 (hm i hi)

theorem past (H : ShapeOn env env' R) (hm : ∀ i ∈ callInfos m, R i.1) (laz : Laze S) :
    lazePast env laz m = lazePast env' laz m := by
  simp only [lazePast, H.hint hm]

theorem pastIf (H : ShapeOn env env' R) (hm : ∀ i ∈ callInfos m, R i.1) (laz : Laze S) :
    lazePastIf env laz m = lazePastIf env' laz m := by
  simp only [lazePastIf, H.snd m hm]

theorem pastFork (H : ShapeOn env env' R) (hm : ∀ i ∈ callInfos m, R i.1) (laz : Laze S) :
    lazePastFork env laz m = lazePastFork env' laz m := by
  simp only [lazePastFork, H.hint hm]

end ShapeOn

/-- The direct calls of `+made` are those of the formula or of `sup`. -/
theorem made_calls {R : Bell → Prop} {p : Nomm} {sup : Option Nomm} (hp : ∀ i ∈ callInfos p, R i.1)
    (hs : ∀ s, sup = some s → ∀ i ∈ callInfos s, R i.1) : ∀ i ∈ callInfos (made p sup), R i.1 := by
  unfold made
  split
  · exact hs _ rfl
  · exact hp

/-- The `%6` case reads the environment through `+sound` at `q`, `r` and `+hinted` at `p` only. -/
theorem sixShape_on {env env' : ShapeEnv} {R : Bell → Prop} (H : ShapeOn env env' R) {p q r : Nomm}
    (cp : ∀ i ∈ callInfos p, R i.1) (cq : ∀ i ∈ callInfos q, R i.1) (cr : ∀ i ∈ callInfos r, R i.1)
    (rp rq rr : GoalS S → SM S (Laze S)) :
    ∀ (fuel : Nat) (laz : Laze S), sixShape env rp rq rr p q r fuel laz = sixShape env' rp rq rr p q r fuel laz
  | 0, _ => rfl
  | fuel + 1, laz => by
    have hu : unsS env q r = unsS env' q r := funext fun nd => by simp only [unsS, H.snd q cq, H.snd r cr]
    simp only [sixShape, sixShape_on H cp cq cr rp rq rr fuel, sixFork, sixBranch, hu, H.pastFork cp]

/-- **`+run-shape` on two environments** (GENERALIZED by track V2 from one environment and its
`need`, `sure` replaced): they agree on `need` and `sure` at the direct calls of the nomm and on
`need` at the traps of its `%mean`s, and where `jet`, `pure`, `cod` are read (`ShapeOn` at a set `R`
holding those bells and the direct calls of `sup`).  The old statement is the instance
`R := fun _ => True`, `env' := ⟨need', sure', env.jet, env.pure, env.cod⟩`. -/
theorem runShape_congr (env env' : ShapeEnv) (R : Bell → Prop) (H : ShapeOn env env' R) :
    ∀ (nm : Nomm), (∀ i ∈ callInfos nm, R i.1 ∧ env.need i.1 = env'.need i.1 ∧ env.sure i.1 = env'.sure i.1) →
      (∀ b ∈ trapBells nm, R b ∧ env.need b = env'.need b) →
      ∀ sup, (∀ s, sup = some s → ∀ i ∈ callInfos s, R i.1) →
      runShape (S := S) env sup nm = runShape env' sup nm := by
  intro nm
  induction nm with
  | n0 a => intro _ _ sup _; funext goal; simp only [runShape]
  | n1 k => intro _ _ sup _; funext goal; simp only [runShape]
  | cons p q ihp ihq =>
    intro hc ht sup hs
    have cp : ∀ i ∈ callInfos p, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have cq : ∀ i ∈ callInfos q, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    funext goal
    simp only [runShape, hp, hq, consNext, H.past cp, H.past cq]
  | n2 p q info ihp ihq =>
    intro hc ht sup hs
    have cp : ∀ i ∈ callInfos p, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have cq : ∀ i ∈ callInfos q, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    funext goal
    cases info with
    | none => simp only [runShape, hp, hq, H.past cp]
    | some i =>
      obtain ⟨b, k⟩ := i
      obtain ⟨rb, h1, h2⟩ := hc (b, k) (by simp [callInfos])
      simp only at rb h1 h2
      have hst : ∀ ned sur, softTest env p q b k ned sur sup = softTest env' p q b k ned sur sup := by
        intro ned sur
        simp only [softTest, H.snd _ (made_calls cp hs), H.hint cp, H.hint cq]
      simp only [runShape, hp, hq, h1, h2, H.pure b rb, H.jet b rb, hst, H.past cp]
  | n3 p ihp =>
    intro hc ht sup hs
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    funext goal
    simp only [runShape, hp]
  | n4 p ihp =>
    intro hc ht sup hs
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    funext goal
    simp only [runShape, hp]
  | n5 p q ihp ihq =>
    intro hc ht sup hs
    have cp : ∀ i ∈ callInfos p, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    funext goal
    simp only [runShape, hp, hq, H.past cp]
  | n6 p q r ihp ihq ihr =>
    intro hc ht sup hs
    have cp : ∀ i ∈ callInfos p, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have cq : ∀ i ∈ callInfos q, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have cr : ∀ i ∈ callInfos r, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    have hr := ihr (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    funext goal
    simp only [runShape, hp, hq, hr, sixShape_on H cp cq cr, sixBranch, H.pastFork cp]
  | n7 p q ihp ihq =>
    intro hc ht sup hs
    have cp : ∀ i ∈ callInfos p, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb]))
      (some p) fun s e => by cases e; exact cp
    funext goal
    simp only [runShape, hp, hq]
  | n10 a v q ihv ihq =>
    intro hc ht sup hs
    have cv : ∀ i ∈ callInfos v, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have cq : ∀ i ∈ callInfos q, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have hv := ihv (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    funext goal
    simp only [runShape, hv, hq, H.past cv, H.past cq]
  | n11s tag q body ihq =>
    intro hc ht sup hs
    have cq : ∀ i ∈ callInfos q, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    funext goal
    simp only [runShape, hq, H.pastIf cq]
  | n11d tag h q body ihh ihq =>
    intro hc ht sup hs
    have ch : ∀ i ∈ callInfos h, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have cq : ∀ i ∈ callInfos q, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have hh := ihh (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    funext goal
    simp only [runShape, hh, hq, H.past ch, H.pastIf cq]
  | n12 p q ihp ihq =>
    intro hc ht sup hs
    have cp : ∀ i ∈ callInfos p, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    funext goal
    simp only [runShape, hp, hq, H.past cp]
  | mean p b q body k ihp ihq =>
    intro hc ht sup hs
    have cp : ∀ i ∈ callInfos p, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have cq : ∀ i ∈ callInfos q, R i.1 := fun i hi => (hc i (by simp [callInfos, hi])).1
    have hp := ihp (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    have hq := ihq (fun i hi => hc i (by simp [callInfos, hi])) (fun b hb => ht b (by simp [trapBells, hb])) sup hs
    obtain ⟨rb, h1⟩ := ht b (by simp [trapBells])
    have hk : meanKonstS env b k = meanKonstS env' b k := by cases k <;> simp only [meanKonstS, H.pure b rb]
    funext goal
    simp only [runShape, hp, hq, h1, hk, H.pastIf cq, H.snd p cp]

end Comp
end SkaModel
end Formalization

open Formalization.SkaModel in
#check @Comp.ShapeOn
open Formalization.SkaModel in
#check @Comp.made_calls
open Formalization.SkaModel in
#check @Comp.sixShape_on
open Formalization.SkaModel in
#check @Comp.runShape_congr
