import lemmas.Run.RunSixNext

/-! # (RUN) for `[%6 p q r]` toward a goal with lazy needs (track RN1, 2026-12-10)

The case `[%6 *]` of `$` under `[%next laz then]` where `laz` has forks or bonds that are not `+none-equivalent`
(Hoon lines 4186 to 4240; the model `sixNextLCS`, `Ska/SccLoopSoft.lean`).

1. `LawN`: what (RUN) says of a compiling step toward goals with a need (`RunLawNG` is `LawN` of a run).
2. `kerf_then`: **`+kerf`, then the step toward the one register** (Hoon lines 4211 to 4213).  For ANY nomm and
   any step that has `LawN`: the composition has `LawN`.  By `kerf_law`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. (RUN) of a step toward goals with a need -/

/-- (RUN) for the nomm `nm` compiled by the step `X` toward `[%next laz th]`: `X` closes no soft call, and with
none open in the final state, from a well-formed state and goal, it has `PostN` and `RunEqN`. -/
def LawN (X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm)
    (nm : Nomm) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    X laz th region sa = some (nex, sb) →
    (softFree sb = true → softFree sa = true) ∧
    (softFree sb = true → StOK sa → GoalN sa laz th → StatPre sa (CGoalL.next laz th) region →
      PostN sa sb laz th region nex ∧ RunEqN env code nm laz th sa sb nex)

theorem RunLawNG.lawN {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} (h : RunLawNG run env code nm) :
    LawN (fun laz th region => run (CGoalL.next laz th) region) env code nm := h

/-! ## 2. `+kerf`, then the step toward the one register -/

set_option maxHeartbeats 800000 in
/-- **`+kerf` of the goal, then the step toward `[%next [%this pro] out]`** (Hoon lines 4211 to 4213:
`=^ [out pro] gen (kerf goal)`, `$(goal [%next (lazy-from-need this+pro) ~ out])`), for any nomm: when the step
has (RUN) toward the register, the two have (RUN) toward the goal.  `KS` is `+kerf` as the model has it: `kerfS`
at `mono` `|` (`twin_kerf`), the lifted `kerf` at `mono` `&` (`Twin.lift`). -/
theorem kerf_then {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    {X : Lazy LS → Jmp → List Nat → CMS TM (NextL LS)} (hX : LawN X env code nm)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) {KS : CMS TM (Nat × Nat)} (tK : Twin KS (kerf ⟨laz, th⟩))
    (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : (do let (out, pro) ← KS
             X (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region : CMS TM (NextL LS)) s0 =
        some (nex, s7))
    (hpre1 : ∀ out pro s1, KS s0 = some ((out, pro), s1) →
      StatPre s1 (CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) region) :
    (softFree s7 = true → softFree s0 = true) ∧
    (softFree s7 = true → StOK s0 → GoalN s0 laz th →
      PostN s0 s7 laz th region nex ∧ RunEqN env code nm laz th s0 s7 nex) := by
  obtain ⟨⟨out, pro⟩, s1, hk, h⟩ := bind_some h
  have hp1 := hpre1 _ _ _ hk
  have hX1 := hX _ _ _ _ _ _ h
  have tw := fun hsf => tK.toLift hk (hX1.1 hsf)
  refine ⟨fun hsf => (tw hsf).1, fun hsf7 hok0 hG => ?_⟩
  obtain ⟨hsf0, hk'⟩ := tw hsf7
  have hsf1 : softFree s1 = true := hX1.1 hsf7
  have KF := kerf_law hk' hsf0 hok0 hG
  obtain rfl := KF.o_eq
  obtain rfl := KF.r_eq
  have hbo1 := KF.bo
  have hre1 := KF.re_lt
  have noent : ∀ q, q ∈ entries (A 0) (ofSure (⟨Need.this s0.g.re, HoonSet.empty⟩ : Sure LS)) → False :=
    fun q hq => by cases hq
  have G1 : GoalN s1 (ofSure ⟨Need.this s0.g.re, HoonSet.empty⟩) (jmp0 s0.g.bo) :=
    ⟨rfl, KF.blk, fun q hq => (noent q hq).elim, fun x hx => by rw [mem_regs_this hx]; exact hre1,
      by rw [lazyRegs_ofSure]; simp [flattenNeed], fun x hx => by rw [mem_regs_this hx]; exact KF.ncond⟩
  obtain ⟨P, E⟩ := hX1.2 hsf7 KF.ok G1 hp1
  have hbo7 := P.bo_le
  have hre7 := P.re_le
  refine ⟨⟨P.ok, by omega, by omega, ?frame, ?keep, P.th_args, ?thnew, P.th_blk, ?ent, ?regs, P.nodup, P.ncond,
    ?cond, ?tags, ?enttag⟩, ?run⟩
  case frame =>
    intro o ho hno
    rw [P.frame o (by omega) (fun q hq => (noent q hq).elim), KF.frame o ho hno]
  case keep =>
    intro o b hb
    obtain ⟨K, hK⟩ := KF.keep o b hb
    obtain ⟨b', hb', hp'⟩ := P.keep o _ hK
    exact ⟨b', hb', hp'⟩
  case thnew =>
    rcases P.th_new with h1 | h1
    · exact Or.inl (by omega)
    · exact Or.inl (by rw [h1]; exact Nat.le_refl _)
  case ent =>
    intro q hq
    obtain ⟨a, b⟩ := P.ent q hq
    rcases a with a | ⟨e, he, _⟩
    · exact ⟨Or.inl (by omega), b⟩
    · exact (noent e he).elim
  case regs =>
    intro x hx
    obtain ⟨a, b⟩ := P.regs x hx
    rcases a with a | a
    · exact ⟨Or.inl (by omega), b⟩
    · exact ⟨Or.inl (by rw [mem_regs_this a]; exact Nat.le_refl _), b⟩
  case cond =>
    intro k e hke
    rcases P.cond k e hke with h1 | ⟨hk1, h1 | ⟨q, hq, _⟩⟩
    · rcases KF.cond k e h1 with h2 | ⟨hk2, q, hq, htag⟩
      · exact Or.inl h2
      · exact Or.inr ⟨Nat.le_of_lt hk2, Or.inr ⟨q, hq, htag⟩⟩
    · exact Or.inr ⟨by omega, Or.inl h1⟩
    · exact (noent q hq).elim
  case tags =>
    intro o t ho ht
    exact P.tags o t (by omega) (by rw [KF.tags]; exact ht)
  case enttag =>
    intro q hq
    obtain ⟨t, ht, h1 | ⟨q', hq', _⟩⟩ := P.ent_tag q hq
    · exact ⟨t, ht, Or.inl h1⟩
    · exact (noent q' hq').elim
  case run =>
    intro σ w subj rs fuel hW hN hRA hO hF hR hS
    obtain ⟨hR1, hRr⟩ := List.pairwise_cons.1 hRA
    have rlt : ∀ l ∈ rs.map (·.1), ∀ x ∈ lazyRegs l, x < s0.g.re := fun l hl => (hN l hl).1
    have hW1 : WOld w s1 (ofSure ⟨Need.this s0.g.re, HoonSet.empty⟩ :: rs.map (·.1)) := by
      refine ⟨fun k x hk => by have := hW.store k x hk; omega, fun q hq => ?_⟩
      obtain ⟨hqo, hqr⟩ := hW.frames q hq
      refine ⟨by omega, fun x hx => ?_⟩
      obtain ⟨hx0, hxl⟩ := hqr x hx
      refine ⟨by omega, fun l hl => ?_⟩
      simp only [List.mem_cons] at hl
      rcases hl with hl | hl
      · rw [hl]; intro hm
        have := mem_regs_this hm; omega
      · exact hxl l (by simp [hl])
    have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl =>
      ⟨fun x hx => by have := rlt l hl x hx; omega, fun q hq => by
        cases hb : HoonMap.get (unpM s0.g) q.o with
        | none => have := (hN l hl).2 q hq; rw [hb] at this; cases this
        | some b =>
          obtain ⟨K, hK⟩ := KF.keep q.o b hb
          rw [hK]; rfl⟩
    have hRA1 : RidersApart ((ofSure ⟨Need.this s0.g.re, HoonSet.empty⟩, A 0) :: rs) :=
      List.pairwise_cons.2 ⟨fun a ha x hx hx' => by
        have := mem_regs_this hx
        have := rlt a.1 (List.mem_map.2 ⟨a, ha, rfl⟩) x hx'; omega, hRr⟩
    have E1 := E w subj rs fuel hW1 hN1 hRA1 hO hF hR hS
    show RunSpec.blur (RunNex w s7 nex subj (riders nex.th.there rs)) =
      RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj nm with
        | some (Tone.zero v) => K w s0 (CGoalL.next laz th) v rs
        | x => x)
    have E1' : RunSpec.blur (RunNex w s7 nex subj (riders nex.th.there rs)) =
        RunSpec.blur (match nommF libT (A 0) code fuel w.trace subj nm with
          | some (Tone.zero v) => K w s1 (CGoalL.next (ofSure ⟨Need.this s0.g.re, HoonSet.empty⟩) (jmp0 s0.g.bo)) v rs
          | x => x) := E1
    rw [E1']
    cases nommF libT (A 0) code fuel w.trace subj nm with
    | none => rfl
    | some t =>
      cases t with
      | zero v =>
        have J := KF.run w v rs hW hN hRA
        rw [riders_cons, riders_cons] at J
        exact congrArg RunSpec.blur J
      | _ => rfl

end Formalization.SkaModel.RunSpec
