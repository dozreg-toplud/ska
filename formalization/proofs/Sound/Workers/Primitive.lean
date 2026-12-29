import proofs.Sound.Run.RunClose
import proofs.Total.RetRun
import proofs.Sound.Workers.EntryClass

namespace Formalization.SkaModel.RunSpec.AtLayout
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy
open Formalization.SkaModel.Total (RunFn stepS)
variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
variable {Ev : Prop} {ans : CallAns} {gul : Noun}
variable {Dom : Type} {project : Dom → Noun} {subrun : RunFn}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

theorem five_pickS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q)
    (z o : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS)
    (h : stepS env snd subrun (Nomm.n5 p q) (CGoalL.pick z o) region sa = some (nex, sb))
    (hps : (EnvIf Ev env.need) sa) (hok : StOK sa) (hG : GoalOK sa (CGoalL.pick z o)) :
    (EnvIf Ev env.need) sb ∧ Post sa sb (CGoalL.pick z o) region nex ∧
      FlatEqOn project ans gul env code (Nomm.n5 p q) (CGoalL.pick z o) sa sb nex ∧ Ents E sb nex.laz := by
  rw [stepS] at h
  obtain ⟨rP, s2, h1, h⟩ := bind_some h
  cases (re_eq sa).symm.trans h1
  obtain ⟨rQ, s2', h2, h⟩ := bind_some h
  cases (re_eq (reS sa)).symm.trans h2
  obtain ⟨ob, s3, h3, h⟩ := bind_some h
  cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  exact five_pick (gul := gul) env code PreOK.envIf hE _ _ p q hp hq region hok hps z o hG h4 h5 h6
    ((copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h7)

theorem three_pickS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (z o : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS)
    (h : stepS env snd subrun (Nomm.n3 p) (CGoalL.pick z o) region sa = some (nex, sb))
    (hps : (EnvIf Ev env.need) sa) (hok : StOK sa) (hG : GoalOK sa (CGoalL.pick z o)) :
    (EnvIf Ev env.need) sb ∧ Post sa sb (CGoalL.pick z o) region nex ∧
      FlatEqOn project ans gul env code (Nomm.n3 p) (CGoalL.pick z o) sa sb nex ∧ Ents E sb nex.laz := by
  rw [stepS] at h
  obtain ⟨r, s2, h1, h⟩ := bind_some h
  cases (re_eq sa).symm.trans h1
  obtain ⟨oc, s3, h3, h⟩ := bind_some h
  cases (emit_eq (reS sa) _ hok.nodrop).symm.trans h3
  exact three_pick (gul := gul) env code PreOK.envIf _ p hp region hok hps z o hG h

theorem three_flatS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p) :
    FlatOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n3 p)) env code (Nomm.n3 p) := by
  intro goal region sa sb nex h hflat hps hok hG _
  cases goal with
  | next laz th => cases hflat
  | pick z o => exact three_pickS (gul := gul) env snd code p hp z o region sa sb nex h hps hok hG
  | done =>
    rw [stepS] at h
    obtain ⟨⟨o0, o1⟩, s2, hd, h⟩ := bind_some h
    obtain ⟨hx, rfl⟩ := doneBlocks_some hok hd
    cases hx
    obtain ⟨r, s3, h1, h⟩ := bind_some h
    cases (re_eq (doneS sa)).symm.trans h1
    obtain ⟨oc, s4, h3, h⟩ := bind_some h
    cases (emit_eq (reS (doneS sa)) _ hok.nodrop).symm.trans h3
    exact three_done (gul := gul) env code PreOK.envIf _ p hp region hok hps h

theorem four_flatS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p) :
    FlatOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n4 p)) env code (Nomm.n4 p) := by
  intro goal region sa sb nex h hflat hps hok hG _
  cases goal with
  | next laz th => cases hflat
  | pick z o =>
    rw [stepS] at h
    obtain ⟨pro, s2, h1, h⟩ := bind_some h
    cases (re_eq sa).symm.trans h1
    obtain ⟨arg, s3, h2, h⟩ := bind_some h
    cases (re_eq (reS sa)).symm.trans h2
    obtain ⟨oc, s4, h3, h⟩ := bind_some h
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
    exact four_pick (gul := gul) env code PreOK.envIf _ p hp region hok hps z o hG h
  | done =>
    rw [stepS] at h
    obtain ⟨pro, s2, h1, h⟩ := bind_some h
    cases (re_eq sa).symm.trans h1
    obtain ⟨arg, s3, h2, h⟩ := bind_some h
    cases (re_eq (reS sa)).symm.trans h2
    obtain ⟨oc, s4, h3, h⟩ := bind_some h
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
    exact four_done (gul := gul) env code PreOK.envIf _ p hp region hok hps h

theorem five_flatS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    FlatOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n5 p q)) env code (Nomm.n5 p q) := by
  intro goal region sa sb nex h hflat hps hok hG _
  cases goal with
  | next laz th => cases hflat
  | pick z o => exact five_pickS (gul := gul) env snd code p q hE hp hq z o region sa sb nex h hps hok hG
  | done =>
    rw [stepS] at h
    obtain ⟨rP, s2, h1, h⟩ := bind_some h
    cases (re_eq sa).symm.trans h1
    obtain ⟨rQ, s2', h2, h⟩ := bind_some h
    cases (re_eq (reS sa)).symm.trans h2
    obtain ⟨ob, s3, h3, h⟩ := bind_some h
    obtain ⟨⟨o0, o1⟩, s2d, hd, h3⟩ := bind_some h3
    obtain ⟨hx, rfl⟩ := doneBlocks_some (StOK_re (StOK_re hok)) hd
    cases hx
    cases (emit_eq (doneS (reS (reS sa))) _ hok.nodrop).symm.trans h3
    obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
    obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
    obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
    exact five_done (gul := gul) env code PreOK.envIf hE _ _ p q hp hq region hok hps h4 h5 h6
      ((copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h7)

theorem loob_none {env : CallEnv} {code : Bell → Option Nomm} {p : Nomm}
    {laz : Lazy LS} {th : Jmp} {sa sb : GenSf TM} {nex : NextL LS} (hok : StOK sa) (hG : GoalN sa laz th)
    (hn : noneEquivalentL laz = true) (E : NextEqOn project ans gul env code p laz th sa sb nex) :
    NextEqOn project ans gul env code (Nomm.n3 p) laz th sa sb nex := by
  intro σ w argD subj rs fuel f hW hN hRA hLA hO hF hR hS
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n3 p) =
      tbind (nommA libT gul ans n w.trace subj p) fun x => some (Tone.zero (wut x)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := E w argD rs n f hW hN hRA hLA hO.pred hF.three
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  have hpE' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
      RunSpec.blur (match nommA libT gul ans n w.trace subj p with
        | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f1 rs
        | r => r) := hpE
  refine ⟨f1, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n3 p) with
      | some (Tone.zero u) => KS (gul := gul) w sa (CGoalL.next laz th) u f1 rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hpE'
    cases tp with
    | one x => exact hpE'
    | two x => exact hpE'
    | zero v =>
      refine hpE'.trans ?_
      show RunSpec.blur (KS (gul := gul) w sa (CGoalL.next laz th) v f1 rs) =
        RunSpec.blur (KS (gul := gul) w sa (CGoalL.next laz th) (wut v) f1 rs)
      have K := fun u => KS_none (gul := gul) hok hn hG.th_args hG.th_blk hG.th_soft w u f1 rs
        (fun q hq r hr => ((hW.frames q hq).2 r hr).1) hN
      rw [K v, K (wut v)]

theorem three_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p) :
    NextOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n3 p)) env code (Nomm.n3 p) := by
  intro laz th region sa sb nex h hps hok hG hE hst
  rw [stepS] at h
  by_cases hn : noneEquivalentL laz = true
  · rw [ite_eq_left hn] at h
    obtain ⟨hpb, PP, EE, gb⟩ := hp laz th region sa sb nex h hps hok hG hE hst
    exact ⟨hpb, PP, loob_none hok hG hn EE, gb⟩
  · rw [ite_eq_right hn] at h
    obtain ⟨a, s1, h1, h⟩ := bind_some h
    cases a with
    | none =>
      have h' : (Option.none : Option (NextL LS × GenSf TM)) = some (nex, sb) := h
      cases h'
    | some x =>
      obtain ⟨r, o⟩ := x
      obtain ⟨P1, hK1, R1⟩ := collapse_stepS (gul := gul) region h1 hok hG (hst.keys laz (by simp [goalNeeds]))
        (fun q hq => hEc.sh _ _ (hE q hq))
        (normT_ents (hst.norm laz (by simp [goalNeeds])) (hst.normB laz (by simp [goalNeeds])))
      obtain ⟨⟨z, o'⟩, s2, h2, h⟩ := bind_some h
      obtain ⟨e1, e2⟩ := forl_some P1.ok h2
      cases e1
      subst e2
      obtain ⟨r', s3, h3, h⟩ := bind_some h
      cases (re_eq (forlS s1 r o)).symm.trans h3
      obtain ⟨oc, s4, h4, h⟩ := bind_some h
      cases (emit_eq (reS (forlS s1 r o)) _ P1.ok.nodrop).symm.trans h4
      exact three_next (gul := gul) env code PreOK.envIf _ p hp region r o P1 (PreOK.envIf _ _ hK1 hps) R1 h

theorem four_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p) :
    NextOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n4 p)) env code (Nomm.n4 p) := by
  intro laz th region sa sb nex h hps hok hG hg hst
  rw [stepS] at h
  obtain ⟨a, s1, h1, h⟩ := bind_some h
  cases a with
  | some x =>
    obtain ⟨r, o⟩ := x
    obtain ⟨⟨pro, th'⟩, s1', h2, h⟩ := bind_some h
    have h2' : some ((r, o), s1) = some ((pro, th'), s1') := h2
    cases h2'
    obtain ⟨arg, s3, h3, h⟩ := bind_some h
    cases (re_eq s1).symm.trans h3
    obtain ⟨oc, s4, h4, h⟩ := bind_some h
    obtain ⟨P1, hK1, R1⟩ := collapse_stepS (gul := gul) region h1 hok hG (hst.keys laz (by simp [goalNeeds]))
      (fun q hq => hEc.sh _ _ (hg q hq))
        (normT_ents (hst.norm laz (by simp [goalNeeds])) (hst.normB laz (by simp [goalNeeds])))
    cases (emit_eq (reS s1) _ P1.ok.nodrop).symm.trans h4
    exact four_next (gul := gul) env code PreOK.envIf _ p hp region r o P1 (PreOK.envIf _ _ hK1 hps) R1 h
  | none =>
    obtain ⟨e1, hn⟩ := collapseS_none h1
    rw [e1] at h
    obtain ⟨⟨pro, th'⟩, s1', h2, h⟩ := bind_some h
    have h2 : (liftS re >>= fun r => (if th.args = [] then pure (r, th.there) else fun _ => Option.none :
        CMS TM (Nat × Nat))) sa = some ((pro, th'), s1') := h2
    obtain ⟨r0, s2, h21, h2⟩ := bind_some h2
    cases (re_eq sa).symm.trans h21
    rw [ite_eq_left hG.th_args] at h2
    have h2' : some ((sa.g.re, th.there), reS sa) = some ((pro, th'), s1') := h2
    cases h2'
    obtain ⟨arg, s3, h3, h⟩ := bind_some h
    cases (re_eq (reS sa)).symm.trans h3
    obtain ⟨oc, s4, h4, h⟩ := bind_some h
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h4
    obtain ⟨P1, R1⟩ := none_stepN (gul := gul) region hok hG hst hn
    exact four_next (gul := gul) env code PreOK.envIf _ p hp region sa.g.re th.there P1 (PreOK.envIf.same (s := sa) rfl hps) R1 h

theorem five_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    NextOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n5 p q)) env code (Nomm.n5 p q) := by
  intro laz th region sa sb nex h hps hok hG hE' hst
  rw [stepS] at h
  obtain ⟨rP, s2, h1, h⟩ := bind_some h
  cases (re_eq sa).symm.trans h1
  obtain ⟨rQ, s2', h2, h⟩ := bind_some h
  cases (re_eq (reS sa)).symm.trans h2
  obtain ⟨ob, s3, h3, h⟩ := bind_some h
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  have h7 := (copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h7
  have P0 : PostN sa (reS (reS sa)) laz th region ⟨laz, th⟩ :=
    PostN.same region (StOK_re (StOK_re hok)) hG hst rfl (by show sa.g.re ≤ sa.g.re + 1 + 1; omega)
      (fun _ => rfl) rfl rfl rfl rfl
  obtain ⟨a, s1, hc, h3⟩ := bind_some h3
  cases a with
  | none =>
    obtain ⟨e1, hn⟩ := collapseS_none hc
    rw [e1] at h3
    have h3 : (if th.args = [] then liftS (emit ⟨[], [Pole.equ sa.g.re (sa.g.re + 1)],
        Termin.hop (jmp0 th.there)⟩) else fun _ => Option.none : CMS TM Nat) (reS (reS sa)) =
        some (ob, s3) := h3
    rw [ite_eq_left hG.th_args] at h3
    cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
    exact five_next_none (gul := gul) env code PreOK.envIf hE _ _ p q hp hq region hok hps hG hn h4 h5 h6 h7
  | some x =>
    obtain ⟨r, o⟩ := x
    obtain ⟨PC, hKC, RC⟩ := collapse_stepS (gul := gul) region hc (StOK_re (StOK_re hok)) P0.goalN
      (hst.keys laz (by simp [goalNeeds])) (fun q hq p hp c hc => hE.sh sa q (hE' q hq) p hp c hc)
        (normT_ents (hst.norm laz (by simp [goalNeeds])) (hst.normB laz (by simp [goalNeeds])))
    obtain ⟨⟨z, o'⟩, s2, h2, h3⟩ := bind_some h3
    obtain ⟨e1, e2⟩ := forl_some PC.ok h2
    cases e1
    subst e2
    cases (emit_eq (forlS s1 r o) _ PC.ok.nodrop).symm.trans h3
    exact five_next (gul := gul) env code PreOK.envIf hE _ _ p q hp hq region r o hok hG hst PC
      (PreOK.envIf _ _ hKC (PreOK.envIf.same (s := sa) rfl hps)) RC h4 h5 h6 h7

theorem law_three (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n3 p)) env code (Nomm.n3 p) :=
  ⟨three_flatS env snd code p hp.next, three_nextS env snd code p hEc hp.next⟩

theorem law_four (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop} (hEc : EntClass E)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n4 p)) env code (Nomm.n4 p) :=
  ⟨four_flatS env snd code p hp.next, four_nextS env snd code p hEc hp.next⟩

theorem law_five (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n5 p q)) env code (Nomm.n5 p q) :=
  ⟨five_flatS env snd code p q hE hp.next hq.next, five_nextS env snd code p q hE hp.next hq.next⟩

end Formalization.SkaModel.RunSpec.AtLayout
