import proofs.Link.Workers.Supply

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 180000
open Lazy SkaModel.RunSpec SkaModel.Raw
open AtLayout
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {p q : Nomm}
  {key : Option Noun} {a : Sock} {offer v : Lay} {z : Worker.Entry} {t sur : NeedOrd} {sf : Bool}
variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
variable {ans : CallAns} {gul : Noun} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
variable {Ev : Prop} {R : RunFn} {E : GenSf TM → Req → Prop}

def poleFor (z : Worker.Entry) (b : Bell) (rin : Option Ring) (key : Option Noun)
    (n : Need) (d : Nat) := callOpR b rin key (pes z (flattenNeed n)) (flattenNeed n) d

theorem poleFor_ok (hk : z = .whole ∨ plainKey key) {n : Need} (hn : needToOrd n = z.need)
    (b : Bell) (rin : Option Ring) (d : Nat) :
    CallOp (poleFor z b rin key n d) b (flattenNeed n) d (chosenMode z) := by
  cases z with
  | whole =>
    obtain ⟨r,rfl⟩ := need_of_ord_this hn
    exact callOpR_pes b rin key [r] r d
  | split t =>
    rcases hk.resolve_left (by intro he; cases he) with rfl | ⟨k,rfl⟩
    · exact callOpR_opt_none _ _ _ _
    · exact callOpR_opt_atom _ _ _ _ _

theorem jumpFor_ok {n : Need} (hn : needToOrd n = z.need) (b : Bell) (rin : Option Ring) :
    TailOp b (jumpBlob b rin z n).fin (flattenNeed n) (chosenMode z) := by
  cases z with
  | whole =>
    obtain ⟨r,rfl⟩ := need_of_ord_this hn
    cases rin
    · exact .jsp _
    · exact .jsf _ _
  | split t => exact .parts (jumpOpR_cases b rin _)

theorem eager (hc : CodeOK libT code) (hen : EnvOK (gul := gul) (env L j) snd code)
    (hE : EntClass E) (hk : z = .whole ∨ plainKey key)
    (hcn : CallNeedOKA (subject offer) ans gul (env L j) code b a p q (chosenMode z) z.need)
    (hp : NextOn (subject offer) ans gul (Ents E) (EnvIf Ev (env L j).need) (R p) (env L j) code p)
    (hq : NextOn (subject offer) ans gul (Ents E) (EnvIf Ev (env L j).need) (R q) (env L j) code q) :
    LawOn (subject offer) ans gul (Ents E) (EnvIf Ev (env L j).need)
      (fun goal region => invoke L j R p q b key goal region z sur false)
      (env L j) code (.n2 p q (some (b,key,a))) := by
  constructor
  · intro goal region sa sb nex hr hf hps hok hG hst
    unfold invoke at hr
    obtain ⟨n,s0,ha,h⟩ := bind_some hr
    have hnb := alloc_rew_noBNN ha
    obtain ⟨M,rfl,hM,hnd,hreg,hord,hnn⟩ := alloc_rew' ha
    obtain ⟨o,u,hcb,h⟩ := bind_some h
    unfold blocks at hcb
    split at hcb
    next ht =>
      have ee : goal = .done ∧ key = none := by
        cases goal <;> cases key <;> simp_all only [isTail,Bool.false_eq_true, and_self]
      obtain ⟨rfl,rfl⟩ := ee
      obtain ⟨o',s3',he,hcb⟩ := bind_some hcb
      cases (emit_eq (rew sa M) _ hok.nodrop).symm.trans he
      have e : some (sa.g.bo,emitS (rew sa M) (jumpBlob b (env L j |>.ring b) z n)) = some (o,u) := hcb
      cases e
      exact tail_done _ _ _ hc hen hE _ _ p q b hp hq hcn hM hnd hreg hord hnn hnb (jumpFor_ok hord b _) h hps hok
    next =>
      exact call_flat _ _ _ hc hen hE _ _ p q b key hp hq hf hcn hM hnd hreg hord hnn hnb
        (poleFor z b ((env L j).ring b) key n) (poleFor_ok hk hord b _) hcb h hps hok hG hst
  · intro laz th region sa sb nex hr hps hok hG hg hst
    unfold invoke at hr
    obtain ⟨n,s0,ha,h⟩ := bind_some hr
    have hnb := alloc_rew_noBNN ha
    obtain ⟨M,rfl,hM,hnd,hreg,hord,hnn⟩ := alloc_rew' ha
    obtain ⟨o,u,hcb,h⟩ := bind_some h
    exact call_next _ _ _ hc hen hE _ _ p q b key hp hq hcn hM hnd hreg hord hnn hnb
      (poleFor z b ((env L j).ring b) key n) (poleFor_ok hk hord b _) hcb h hps hok hG
      (hst.keys laz (List.mem_singleton.2 rfl)) hg (hst.norm laz (List.mem_singleton.2 rfl))
      (hst.normB laz (List.mem_singleton.2 rfl))

end
end Formalization.Link.Workers.Run
