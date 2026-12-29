import proofs.Sound.Run.RunLaxOrd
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

def subject (offer : Lay) (x : {n : Noun // fitsLay offer n = true}) : Noun := x.1

theorem restrict {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {n : Nomm}
    (h : LawA ans gul G pre run env code n) : LawOn project ans gul G pre run env code n := by
  constructor
  · intro goal region a b nx hr hf hp ha hg hs
    obtain ⟨e,p,E,g⟩ := h.flat goal region a b nx hr hf hp ha hg hs
    exact ⟨e,p,fun w x => E w (project x),g⟩
  · intro laz th region a b nx hr hp ha hg he hs
    obtain ⟨e,p,E,g⟩ := h.next laz th region a b nx hr hp ha hg he hs
    exact ⟨e,p,fun w x => E w (project x),g⟩

theorem slot (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (ax : Nat) {E : GenSf TM → Req → Prop} (hE : EntClass E) :
    LawOn project ans gul (Ents E) (EnvIf Ev env.need) (stepS env snd subrun (.n0 ax)) env code (.n0 ax) := by
  have e : stepS env snd subrun (.n0 ax) = (runLCS2 env snd (.n0 ax) : CGoalL LS → List Nat → CMS TM (NextL LS)) := by
    funext g r
    rw [Total.runLCS2_step]
    cases g <;> simp only [stepS]
  rw [e]
  exact restrict (law_zero env snd code ax hE)

theorem constant (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (k : Noun) :
    LawOn project ans gul (Ents (WorkerE env.need)) (EnvIf Ev env.need) (stepS env snd subrun (.n1 k)) env code (.n1 k) := by
  have e : stepS env snd subrun (.n1 k) = (runLCS2 env snd (.n1 k) : CGoalL LS → List Nat → CMS TM (NextL LS)) := by
    funext g r
    rw [Total.runLCS2_step]
    cases g <;> simp only [stepS]
  rw [e]
  exact restrict (worker_one env snd code k)

variable {offer after : Lay}
theorem seven_flat {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {p q : Nomm}
    (hl : layOf p offer = some after) (hc : CodeOK libT code) (hp : NextOn (subject offer) ans gul G pre rp env code p) (hq : FlatOn (subject after) ans gul G pre rq env code q) :
    FlatOn (subject offer) ans gul G pre (fun goal region => rq goal region >>= fun nex => rp nex.goal region) env code
      (Nomm.n7 p q) := by
  intro goal region sa sb nex hr hflat hpre hok hG hst
  obtain ⟨nq, s1, hrq, hrp⟩ := bind_some hr
  obtain ⟨hpre1, Pq, Eq, g1⟩ := hq goal region sa s1 nq hrq hflat hpre hok hG hst
  obtain ⟨hpreb, Pp, Ep, gb⟩ := hp nq.laz nq.th region s1 sb nex hrp hpre1 Pq.ok (Pq.goalN hok hG) g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
  refine ⟨hpreb, Pq.then Pp, ?_, gb⟩
  intro σ w argD subj rs fuel f hW hN hRA hD hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.seven hc
  cases fuel with
  | zero => simp [nommA] at hS
  | succ n =>
  have hh := hinted_seven env.cod p q
  -- the world, the riders and the need that `q` handed back, in the state between
  have hW1 : WOld w s1 (nq.laz :: rs.map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) Pq.re_le, fun e he => by
      obtain ⟨ho, hrg⟩ := hW.frames e he
      refine ⟨Nat.lt_of_lt_of_le ho Pq.bo_le, fun r hr => ?_⟩
      obtain ⟨hlt, hne⟩ := hrg r hr
      refine ⟨Nat.lt_of_lt_of_le hlt Pq.re_le, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · intro hx; have := (Pq.regs r hx).1; omega
      · exact hne l hl, by wold_good⟩
  have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl =>
    ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) Pq.re_le,
      fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((nq.laz, A 0, whole) :: rs) :=
    List.pairwise_cons.2 ⟨fun b hb x hx hx' => by
      have a := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
      have := (Pq.regs x hx).1; omega, hRA⟩
  have hL1 : LabApart s1 nq.laz (ridersE rs ++ w.frames) := fun e he _ x hx hxe => by
    have h1 := (Pq.ent e he).1
    rcases List.mem_append.1 hx with hx | hx
    · have := hN.ridersE_lt hok x hx; omega
    · have := (hW.frames x hx).1; omega
  refine seven_eq w code n sa s1 sb p q goal nq nex subj f rs hS ?_
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := Ep w argD rs n f hW1 hN1 hA1 hL1 hO.pred hFp
    (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr)) hSp
  exact ⟨f1, hpE, fun v hpv hSq => Eq w ⟨v,law_layOf (gul := gul) code p offer after subj v _ w.trace hl argD.property (nommA_prod hO hpv).choose_spec⟩ rs n f1 hW hN hRA hD hO.pred (hFq _ w.trace v (nommA_prod hO hpv).choose_spec)
    (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr)) hSq⟩

/-- **(RUN) at `[%7 p q]` toward a goal with a need in the class `G`.** -/
theorem seven_next {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {p q : Nomm}
    (hl : layOf p offer = some after) (hc : CodeOK libT code) (hp : NextOn (subject offer) ans gul G pre rp env code p) (hq : NextOn (subject after) ans gul G pre rq env code q) :
    NextOn (subject offer) ans gul G pre (fun goal region => rq goal region >>= fun nex => rp nex.goal region) env code
      (Nomm.n7 p q) := by
  intro laz th region sa sb nex hr hpre hok hG hg hst
  obtain ⟨nq, s1, hrq, hrp⟩ := bind_some hr
  obtain ⟨hpre1, Pq, Eq, g1⟩ := hq laz th region sa s1 nq hrq hpre hok hG hg hst
  obtain ⟨hpreb, Pp, Ep, gb⟩ := hp nq.laz nq.th region s1 sb nex hrp hpre1 Pq.ok Pq.goalN g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
  refine ⟨hpreb, Pq.then Pp, ?_, gb⟩
  intro σ w argD subj rs fuel f hW hN hRA hL hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.seven hc
  cases fuel with
  | zero => simp [nommA] at hS
  | succ n =>
  have hh := hinted_seven env.cod p q
  have hW1 : WOld w s1 (nq.laz :: rs.map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) Pq.re_le, fun e he => by
      obtain ⟨ho, hrg⟩ := hW.frames e he
      refine ⟨Nat.lt_of_lt_of_le ho Pq.bo_le, fun r hr => ?_⟩
      obtain ⟨hlt, hne⟩ := hrg r hr
      refine ⟨Nat.lt_of_lt_of_le hlt Pq.re_le, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · intro hx
        rcases (Pq.regs r hx).1 with h | h
        · omega
        · exact hne laz List.mem_cons_self h
      · exact hne l (List.mem_cons_of_mem _ hl), by wold_good⟩
  have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl =>
    ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) Pq.re_le,
      fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((nq.laz, A 0, whole) :: rs) :=
    List.pairwise_cons.2 ⟨fun b hb x hx hx' => by
      rcases (Pq.regs x hx).1 with h | h
      · have a := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
        omega
      · exact (List.pairwise_cons.1 hRA).1 b hb x h hx', (List.pairwise_cons.1 hRA).2⟩
  have hL1 : LabApart s1 nq.laz (ridersE rs ++ w.frames) := fun e he hs x hx hxe => by
    rcases (Pq.ent e he).1 with h1 | ⟨e0, he0, heq⟩
    · rcases List.mem_append.1 hx with hx | hx
      · have := hN.ridersE_lt hok x hx; omega
      · have := (hW.frames x hx).1; omega
    · -- an entry of the goal's need that is at a soft label after `q` was at one before: a block stays a block
      have hs0 : (HoonMap.get sa.sofp e0.o).isSome = true := by
        rcases hG.ent e0 he0 with ⟨hb, _⟩ | hl
        · cases hb' : HoonMap.get (unpM sa.g) e0.o with
          | none => rw [hb'] at hb; cases hb
          | some b =>
            obtain ⟨b1, hb1, _⟩ := Pq.keep e0.o b hb'
            have hno := Pq.ok.not_label (o := e0.o) (by rw [hb1]; rfl)
            rw [heq] at hno
            rw [hno] at hs
            cases hs
        · exact hl
      exact hL e0 he0 hs0 x hx (hxe.trans heq.symm)
  refine seven_eq w code n sa s1 sb p q (CGoalL.next laz th) nq nex subj f rs hS ?_
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := Ep w argD rs n f hW1 hN1 hA1 hL1 hO.pred hFp
    (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr)) hSp
  exact ⟨f1, hpE, fun v hpv hSq => Eq w ⟨v,law_layOf (gul := gul) code p offer after subj v _ w.trace hl argD.property (nommA_prod hO hpv).choose_spec⟩ rs n f1 hW hN hRA hL hO.pred (hFq _ w.trace v (nommA_prod hO hpv).choose_spec)
    (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr)) hSq⟩

/-- **The law of `[%7 p q]` from the laws of `p` and `q`, in whatever class of needs and under whatever premise
on the soft calls the two are stated in.**  The only other premise is on the table: `CodeOK`. -/
theorem seven_law {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {p q : Nomm}
    (hl : layOf p offer = some after) (hc : CodeOK libT code) (hp : LawOn (subject offer) ans gul G pre rp env code p) (hq : LawOn (subject after) ans gul G pre rq env code q) :
    LawOn (subject offer) ans gul G pre (fun goal region => rq goal region >>= fun nex => rp nex.goal region) env code (Nomm.n7 p q) :=
  ⟨seven_flat hl hc hp.next hq.flat, seven_next hl hc hp.next hq.next⟩
end Formalization.SkaModel.RunSpec.AtLayout
