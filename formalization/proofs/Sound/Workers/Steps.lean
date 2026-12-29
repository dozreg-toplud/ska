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

theorem six_steps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (p q r : Nomm)
    (goal : CGoalL LS) (region : List Nat) (s0 s7 : GenSf TM) (nex : NextL LS)
    (h : stepS env snd subrun (Nomm.n6 p q r) goal region s0 = some (nex, s7)) (hflat : Flat goal) :
    ∃ nex1 s1 nex0 s2 s5 yes nuh nexCond s6,
      SixSteps (subrun p) (subrun q) (subrun r) goal region s0 nex1 s1
        nex0 s2 s5 yes nuh nexCond s6 ∧
      copyLS nexCond (sideNeed yes nuh nex0.laz nex1.laz) s6 = some (nex, s7) := by
  cases goal
  case next laz th => cases hflat
  all_goals
    simp only [stepS] at h
    obtain ⟨nex1, s1, h1, h⟩ := bind_some h
    obtain ⟨nex0, s2, h0, h⟩ := bind_some h
    obtain ⟨yes, s3, hy, h⟩ := bind_some h
    obtain ⟨nuh, s4, hn, h⟩ := bind_some h
    obtain ⟨u1, s4a, ht1, h⟩ := bind_some h
    obtain ⟨u2, s5, ht2, h⟩ := bind_some h
    by_cases ha0 : nex0.th.args ≠ []
    · rw [ite_eq_left ha0] at h; cases h
    rw [ite_eq_right ha0] at h
    by_cases ha1 : nex1.th.args ≠ []
    · rw [ite_eq_left ha1] at h; cases h
    rw [ite_eq_right ha1] at h
    obtain ⟨nexCond, s6, hc, h⟩ := bind_some h
    exact ⟨nex1, s1, nex0, s2, s5, yes, nuh, nexCond, s6,
      ⟨h1, h0, ⟨s3, s4, s4a, hy, hn, ht1, ht2⟩, Classical.not_not.1 ha0, Classical.not_not.1 ha1, hc⟩, h⟩

theorem six_flat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q r : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : FlatOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p) (hq : FlatOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q)
    (hr : FlatOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun r) env code r) : FlatOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n6 p q r)) env code (Nomm.n6 p q r) := by
  intro goal region s0 s7 nex h hflat hp0 hok hG _
  obtain ⟨nex1, s1, nex0, s2, s5, yes, nuh, nexCond, s6, st, hb⟩ :=
    six_steps env snd p q r goal region s0 s7 nex h hflat
  exact six_main (gul := gul) env code PreOK.envIf hE _ _ _ p q r hp hq hr goal region s0 hflat hp0 hok hG st nex s7
    ((copyLS_noSofp _ _).toLift hb)

theorem law_sixS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (p q r : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E) (hPc : ∀ s q, E s q → PieceQ s q)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q)
    (hr : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun r) env code r) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n6 p q r)) env code (Nomm.n6 p q r) :=
  ⟨six_flat env snd code p q r hE hp.flat hq.flat hr.flat,
    fun laz th region sa sb nex h hp0 hok hG hg hpre => by
    have h' : sixNextLCS (subrun p) (subrun q) (subrun r) q r laz th
        region sa = some (nex, sb) := by simpa only [stepS] using h
    exact sixNextLCS_lawS (gul := gul) env code hE _ _ _ p q r hp.flat hq.next hr.next laz th region sa
      sb nex h' hp0 hok hG (fun x hx => hPc _ _ (hg x hx)) (fun x hx => hE.sh _ _ (hg x hx)) hpre⟩

theorem cons_pickS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q)
    (z oo : Jmp) (region : List Nat) {sa sb : GenSf TM} {nex : NextL LS}
    (h : stepS env snd subrun (Nomm.cons p q) (CGoalL.pick z oo) region sa = some (nex, sb))
    (hps : (EnvIf Ev env.need) sa) (hok : StOK sa) :
    (EnvIf Ev env.need) sb ∧ Post sa sb (CGoalL.pick z oo) region nex ∧
      FlatEqOn project ans gul env code (Nomm.cons p q) (CGoalL.pick z oo) sa sb nex ∧ Ents E sb nex.laz := by
  rw [stepS] at h
  rotate_left
  · intro e; cases e
  obtain ⟨g, s0, hg, h⟩ := bind_some h
  have hg' : some (CGoalL.pick z oo, sa) = some (g, s0) := hg
  cases hg'
  obtain ⟨o, s3, h3, h⟩ := bind_some (x := liftS (emit ⟨[], [], Termin.bom none⟩)) h
  cases (emit_eq sa _ hok.nodrop).symm.trans h3
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  exact cons_pick (gul := gul) env code PreOK.envIf hE _ _ p q hp hq region hok hps z oo h4 h5 h6
    ((copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h7)

theorem cons_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hEP : ∀ s q, E s q → PieceQ s q)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    NextOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.cons p q)) env code (Nomm.cons p q) := by
  intro laz th region sa sb nex h hps hok G gE hst
  rw [stepS] at h
  rotate_left
  · intro e; cases e
  obtain ⟨g, s0, hg, h⟩ := bind_some h
  have hg' : some (CGoalL.next laz th, sa) = some (g, s0) := hg
  cases hg'
  obtain ⟨⟨hed, tel, o⟩, s2, h1, h⟩ := bind_some h
  obtain ⟨nexh, s3, h2, h⟩ := bind_some h
  obtain ⟨nexFol0, s4, h3, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h4, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h5, h6⟩ := bind_some h
  exact cons_next (gul := gul) env code PreOK.envIf hE (fun s q _ _ h => hEP s q h) _ _ p q hp hq region hok hps G gE hst h1 h2
    h3 h4 h5
    ((copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h6)

theorem law_cons (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hEP : ∀ s q, E s q → PieceQ s q)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.cons p q)) env code (Nomm.cons p q) := by
  have hn := cons_nextS (gul := gul) env snd code p q hE hEP hp.next hq.next
  refine ⟨?_, hn⟩
  intro goal region sa sb nex hr hflat hps hok hG hst
  cases goal with
  | next laz th => exact hflat.elim
  | pick z oo => exact cons_pickS (gul := gul) env snd code p q hE hp.next hq.next z oo region hr hps hok
  | done =>
    -- the run toward `%done` is `+simple-next`, then the run toward the need of the new register
    let run' : CGoalL LS → List Nat → CMS TM (NextL LS) := fun g region =>
      match g with
      | CGoalL.pick _ _ => fun _ => none
      | g => stepS env snd subrun (Nomm.cons p q) g region
    have hn' : NextOn project ans gul (Ents E) (EnvIf Ev env.need) run' env code (Nomm.cons p q) :=
      fun laz th region sa sb nex h => hn laz th region sa sb nex h
    have hrun : ∀ goal region sa r, run' goal region sa = some r →
        ∃ nz s1, liftS (simpleNextL goal) sa = some (nz, s1) ∧
          run' (CGoalL.next nz.laz nz.th) region s1 = some r := by
      intro goal region sa r h
      cases goal with
      | pick z oo => cases h
      | next laz th => exact ⟨⟨laz, th⟩, sa, rfl, h⟩
      | done =>
        have h' : stepS env snd subrun (Nomm.cons p q) CGoalL.done region sa = some r := h
        rw [stepS] at h'
        obtain ⟨g, s0, hg, h'⟩ := bind_some h'
        obtain ⟨r0, sA, hr0, hg⟩ := bind_some hg
        obtain ⟨o0, sB, ho0, hg⟩ := bind_some hg
        have hg' : some (CGoalL.next (ofSure (lazyReg r0)) (jmp0 o0), sB) = some (g, s0) := hg
        cases hg'
        refine ⟨⟨ofSure (lazyReg r0), jmp0 o0⟩, s0, ?_, ?_⟩
        · simp only [simpleNextL]
          rw [liftS_bind, cms_bind_some _ hr0, liftS_bind, cms_bind_some _ ho0]
          rfl
        · show stepS env snd subrun (Nomm.cons p q) (CGoalL.next (ofSure (lazyReg r0)) (jmp0 o0)) region s0 =
            some r
          rw [stepS]
          rotate_left
          · intro e; cases e
          exact h'
    exact flat_of_simple (gul := gul) (fun s sur => Ents.ofSure E s sur) PreOK.envIf hrun hn' CGoalL.done region sa sb nex hr
      hflat hps hok hG hst

theorem ten_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (a : Nat) (v q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hEP : ∀ s q, E s q → PieceQ s q)
    (hv : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun v) env code v)
    (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    NextOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n10 a v q)) env code (Nomm.n10 a v q) := by
  intro laz th region sa sb nex h hps hok G gE hst
  rw [stepS] at h
  obtain ⟨nx, s0, hg, h⟩ := bind_some h
  have hg' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hg
  cases hg'
  obtain ⟨⟨don, rcp, o⟩, s2, h1, h⟩ := bind_some h
  obtain ⟨nexh, s3, h2, h⟩ := bind_some h
  obtain ⟨nexFol0, s4, h3, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h4, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h5, h6⟩ := bind_some h
  exact ten_next (gul := gul) env code PreOK.envIf hE (fun s q _ _ h => hEP s q h) _ _ a v q hv hq region hok hps G gE hst h1 h2
    h3 h4 h5
    ((copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h6)

theorem law_ten (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (a : Nat) (v q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hEP : ∀ s q, E s q → PieceQ s q)
    (hv : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun v) env code v)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n10 a v q)) env code (Nomm.n10 a v q) := by
  have hn := ten_nextS (gul := gul) env snd code a v q hE hEP hv.next hq.next
  -- the run begins with `+simple-next` and goes on as the run toward what it handed back
  have hrun : ∀ (goal : CGoalL LS) (region : List Nat) (sa : GenSf TM) r,
      stepS env snd subrun (Nomm.n10 a v q) goal region sa = some r →
      ∃ nz s1, liftS (simpleNextL goal) sa = some (nz, s1) ∧
        stepS env snd subrun (Nomm.n10 a v q) (CGoalL.next nz.laz nz.th) region s1 = some r := by
    intro goal region sa r h
    rw [stepS] at h
    obtain ⟨nz, s1, hg, h'⟩ := bind_some h
    refine ⟨nz, s1, hg, ?_⟩
    rw [stepS]
    exact h'
  exact ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf hrun hn, hn⟩

theorem law_two_none (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n2 p q none)) env code (Nomm.n2 p q none) := by
  have e : (stepS env snd subrun (Nomm.n2 p q none) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      callLS env (subrun p) (subrun q) p q none := by
    funext goal region
    rw [stepS]
  rw [e]
  have hn := two_nextS (gul := gul) env code hE _ _ p q hp.next hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf (fun goal region sa r h => ?_) hn, hn⟩
  unfold callLS at h
  obtain ⟨nz, s1, hsn, h⟩ := bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show (liftS (simpleNextL (CGoalL.next nz.laz nz.th)) >>= _) s1 = some r
  rw [cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

theorem twelve_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : NextOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    NextOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n12 p q)) env code (Nomm.n12 p q) := by
  intro laz th region sa sb nex h hps hok hG hg hst
  rw [stepS] at h
  obtain ⟨nx, s0, hsn, h⟩ := bind_some h
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨⟨out, pro⟩, s1, hk, h⟩ := bind_some h
  have KF := kerf_lawS (gul := gul) hk hok hG (hst.keys laz (List.mem_singleton.2 rfl)) (fun q hq => hE.sh _ _ (hg q hq))
    (hst.norm laz (List.mem_singleton.2 rfl)) (hst.normB laz (List.mem_singleton.2 rfl))
  obtain ⟨rPath, s2, h1, h⟩ := bind_some h
  cases (re_eq s1).symm.trans h1
  obtain ⟨rRef, s2', h2, h⟩ := bind_some h
  cases (re_eq (reS s1)).symm.trans h2
  obtain ⟨o, s3, h3, h⟩ := bind_some h
  cases (emit_eq (reS (reS s1)) _ KF.ok.nodrop).symm.trans h3
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  exact twelve_after_kerf env code PreOK.envIf hE _ _ p q hp hq region hok hps KF h4 h5 h6
    ((copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h7)

theorem law_twelve (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun p) env code p)
    (hq : LawOn project ans gul (Ents E) (EnvIf Ev env.need) (subrun q) env code q) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (Nomm.n12 p q)) env code (Nomm.n12 p q) := by
  have hn := twelve_nextS env snd code p q hE hp.next hq.next
  have hrun : ∀ (goal : CGoalL LS) (region : List Nat) (sa : GenSf TM) r,
      stepS env snd subrun (Nomm.n12 p q) goal region sa = some r →
      ∃ nz s1, liftS (simpleNextL goal) sa = some (nz, s1) ∧
        stepS env snd subrun (Nomm.n12 p q) (CGoalL.next nz.laz nz.th) region s1 = some r := by
    intro goal region sa r h
    rw [stepS] at h
    obtain ⟨nz, s1, hg, h'⟩ := bind_some h
    refine ⟨nz, s1, hg, ?_⟩
    rw [stepS]
    exact h'
  exact ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf hrun hn, hn⟩

end Formalization.SkaModel.RunSpec.AtLayout
