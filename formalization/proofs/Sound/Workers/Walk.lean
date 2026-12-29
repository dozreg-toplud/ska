import proofs.Sound.Workers.Post
import proofs.Total.SoftRetFold

namespace Formalization.SkaModel.RunSpec
open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {libS : Lib} [LibAt libS]
/-- What a body supplies at the end of the recursive walk. -/
structure WorkerWalk (need : Bell → Option NeedOrd) (s : GenSf TM) (nx : NextL LS) : Prop where
  post : Post (GenSf.ofGen gen0) s .done [] nx
  entries : Ents (PieceE need) s nx.laz
  env : EnvSoft need s

variable {s u : GenSf TM} {nx : NextL LS} {need : Bell → Option NeedOrd}
    {o r : Nat} {gul : Noun}

theorem WorkerWalk.soft (w : WorkerWalk need s nx) : S1All need s nx :=
  w.post.workerSoft w.entries w.env stOK_gen0 (fun x => HoonMap.get_empty x)

def unaryArg (o r : Nat) : NextL LS := ⟨ofSure ⟨.this r,HoonSet.empty⟩,jmp0 o⟩

theorem WorkerWalk.kerf (w : WorkerWalk need s nx)
    (hk : kerfS nx s = some ((o,r),u)) :
    KerfPostS (gul := gul) s u nx.laz nx.th o r :=
  kerf_lawS hk w.post.ok (Post.goalN (goal := .done) stOK_gen0 trivial w.post) w.post.keys
    (fun q hq => (EntClass.piece need).sh _ _ (w.entries q hq)) w.post.norm w.post.normB

include libS in
theorem WorkerWalk.unary {env : CallEnv} (w : WorkerWalk env.need s nx)
    (hk : kerfS nx s = some ((o,r),u)) :
    WorkerWalk env.need u (unaryArg o r) := by
  have k := w.kerf (gul := A 0) hk
  obtain ⟨G,hst⟩ := kerf_mid (region := []) w.post.ok k
  have hs : EnvIf True env.need u :=
    PreOK.envIf s u (RecK.of_reqOld w.post.ok.softTop k.soft_keys k.req_old) (fun _ => w.env)
  obtain ⟨_,P,R,hE⟩ := zero_next_one (ans := default) (gul := A 0)
    (E := PieceE env.need) (pre := EnvIf True env.need) env (fun _ => none) []
    hs k.ok G (fun _ h => by cases h) hst
  exact ⟨w.post.then (kerf_thenS k P R).1,hE,hs trivial⟩

structure ReadySoft (need : Bell → Option NeedOrd) (s : GenSf TM) (o : Nat) : Prop where
  all : AllOK need ⟨s.g,s.soft,HoonMap.empty⟩
  start : ∀ x e, HoonMap.get s.soft x = some e → StartOK ⟨s.g,s.soft,HoonMap.empty⟩ x e (jmp0 o)
  ret : ∀ x e, HoonMap.get s.soft x = some e → RetPre s.g x e

theorem WorkerWalk.ready (w : WorkerWalk need s nx)
    (hn : ∀ b ned, need b = some ned → ordNoLax ned = true) :
    ReadySoft need s nx.th.there := by
  have A := w.soft
  exact ⟨(A.pre.allOK A.s1Pre.wi.tries).noLab fun l => HoonMap.get_empty l,
    fun x _ he => (WExt.refl s (PendP s nx.laz)).start HoonMap.empty he (A.s1Pre.start x),
    retPre_of_preR A.pre hn A.sh A.nod.1 A.rnorm⟩

end Formalization.SkaModel.RunSpec
