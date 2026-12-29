import proofs.Sound.Run.RunMedeLaw
import proofs.Sound.Run.RunBornTail

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy Worker

def TreeQ (s : GenSf TM) (q : Req) : Prop :=
  ∀ p, HoonMap.get s.sofp q.o = some p → SoftTree q.sur

def WorkerE (need : Bell → Option NeedOrd) (s : GenSf TM) (q : Req) : Prop :=
  PieceE need s q ∧ TreeQ s q

theorem EntClass0.tree : EntClass0 TreeQ := by
  refine ⟨fun s q h p hp => ?_, fun s s' q h e _ p hp => ?_,
    fun s s' q q' p p' h hp _ _ _ _ _ hT _ _ => hT.2 (h p hp),
    fun s s' q q' p p' h hp _ _ _ _ _ hT _ _ => hT.2 (h p hp),
    fun s s' q h e _ p hp => ?_⟩
  · rw [h] at hp; cases hp
  · exact h p (e ▸ hp)
  · exact h p (e ▸ hp)

theorem EntClass.worker (need : Bell → Option NeedOrd) : EntClass (WorkerE need) :=
  ⟨(EntClass.piece need).toEntClass0.and EntClass0.tree,fun s q h => (EntClass.piece need).sh s q h.1⟩

theorem Ents.workerPiece {s : GenSf TM} {laz : Lazy LS} {need : Bell → Option NeedOrd}
    (h : Ents (WorkerE need) s laz) : Ents (PieceE need) s laz := fun q hq => (h q hq).1

theorem Ents.workerTree {s : GenSf TM} {laz : Lazy LS} {need : Bell → Option NeedOrd}
    (h : Ents (WorkerE need) s laz) : ∀ e ∈ laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → SoftTree e.sure :=
  fun e he => (h ⟨e.o,e.sure,A 0,whole⟩ (List.mem_map.mpr ⟨e,he,rfl⟩)).2

variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
variable {Ev : Prop} {ans : CallAns} {gul : Noun}

theorem worker_one (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (k : Noun) :
    LawA ans gul (Ents (WorkerE env.need)) (EnvIf Ev env.need) (runLCS2 env snd (.n1 k)) env code (.n1 k) := by
  refine ⟨run_one_flat env snd code k (Ents.ofSure _),?_⟩
  intro laz th region sa sb nex h hd hok hG hE hpre
  obtain ⟨hp,post,he,_⟩ := one_next_P (ans := ans) (gul := gul) env snd code k laz th region sa sb nex h hd hok
    hG hE.workerPiece hpre
  refine ⟨hp,post,he,?_⟩
  simp only [runLCS2] at h
  obtain ⟨o,s2,_,h⟩ := bind_some h
  change some ((⟨ofSure Sure.bunt,jmp0 o⟩ : NextL LS),s2) = some (nex,sb) at h
  cases h
  exact Ents.ofSure _ _ _

theorem BornIn.worker {need : Bell → Option NeedOrd} (ht : ∀ b n, need b = some n → Tree n) :
    BornIn need (WorkerE need) := by
  intro s q p c hp hc hq hnl hfl hsh hn
  refine ⟨BornIn.piece need s q p c hp hc hq hnl hfl hsh hn, fun _ _ => ?_⟩
  exact ⟨by rw [hsh.1]; exact ht _ _ hn,.inr hsh.2.2.2⟩

end Formalization.SkaModel.RunSpec
