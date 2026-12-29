import proofs.Total.EntRun
import proofs.Link.Workers.Generic

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw

def Closed (L : LongB FinMap) (n : Nomm) := ∀ x, x ∈ callB n → ∃ m, realOf L.code x = some m

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c : CacheX} {who : Bell} {n : Nomm}
    {p q : Nomm} {offer : Lay} {key : Option Noun} {a : Sock} {mode : Bool} {k : Nat}

theorem included : ∀ (nm : Nomm) (b : Bell), b ∈ meanB nm → b ∈ callB nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n0 a => intro b hb; simp [meanB] at hb
  | n1 x => intro b hb; simp [meanB] at hb
  | n2 p q info ihp ihq =>
    intro b hb
    cases info with
    | none =>
      simp only [meanB, callB, List.mem_append] at hb ⊢
      exact hb.imp (ihp b) (ihq b)
    | some bk =>
      obtain ⟨b', k⟩ := bk
      simp only [meanB, callB, List.mem_cons, List.mem_append] at hb ⊢
      exact Or.inr (hb.imp (ihp b) (ihq b))
  | n3 p ih => intro b hb; exact ih b hb
  | n4 p ih => intro b hb; exact ih b hb
  | n5 p q ihp ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n6 p q r ihp ihq ihr =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (Or.imp (ihq b) (ihr b))
  | n7 p q ihp ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | n10 a v q ihv ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihv b) (ihq b)
  | n11s tag q body ih => intro b hb; exact ih b hb
  | n11d tag h q body ihh ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihh b) (ihq b)
  | n12 p q ihp ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_append] at hb ⊢
    exact hb.imp (ihp b) (ihq b)
  | mean p b' q body k ihp ihq =>
    intro b hb
    simp only [meanB, callB, List.mem_cons, List.mem_append] at hb ⊢
    exact hb.imp id (Or.imp (ihp b) (ihq b))

theorem Closed.static (hc : Closed L n) (hL : Valid L) (ha : Axis10 n) : Static L n := by
  refine ⟨by rw [Shape.codeTab_nomm]; exact Shape.sound_depth hL.inv ha hc _,?_⟩
  intro b hb
  obtain ⟨_,hm⟩ := hc b (included n b hb)
  exact Shape.mean_total hL.inv hm

theorem Closed.hint (hc : Closed L n) : Hinted (codeTabOf L.code).pure n := by
  apply hinted_of
  intro b hb
  obtain ⟨m,hm⟩ := hc b hb
  rw [← Shape.codeTab_nomm] at hm
  obtain ⟨e,he,_⟩ := Option.map_eq_some_iff.mp hm
  exact ⟨e.2.1,by simp [CodeTab.pure,he]⟩

theorem baked_ok (hL : Valid L) (hx : ∃ m, realOf L.code who = some m) (j : JX FinMap Total.Regs) :
    ∃ t, (env L j).need who = some t ∧ ShapeOK t := by
  obtain ⟨m,hm,ha,_⟩ := Cold.model_total hL.inv hL.cover hL.inside hx j
  obtain ⟨t,ht,hc⟩ := plan_total ha
  obtain ⟨r,hr,_⟩ := hc.tree.baked who.less
  exact ⟨r,by simp [env,bakedFor,planFor,hm,ht,hr],snormO_shapeOK _ (bakeNeedOrd_norm _ _ _ hr)⟩

theorem soft_ok (L j snd) : SofOK (env L j) snd := by
  intro a p q b nd hh
  simp only [env,Drv.sofTestS,Bool.and_eq_true,Bool.not_eq_true'] at hh
  exact hh.1

theorem total_call (hL : Valid L) (hc : Memo L j c) (hx : ∃ m, realOf L.code who = some m)
    (ha : Axis10 p) (pR : RunKeepsR (env L j) (run L j mode k offer) p)
    (qR : RunKeepsR (env L j) (run L j mode k offer) q) (key : Option Noun) (a : Sock) :
    RunKeepsE (env L j) (run L j mode (k+1) offer) (.n2 p q (some (who,key,a))) := by
  intro hh goal region s hf h0
  simp only [run,step]
  cases hu : unused ((env L j).pure who) goal with
  | true =>
    rw [ite_eq_left rfl]
    apply runKeepsE_n2 (sndOK_sndOf _) (soft_ok _ _ _) _ pR qR hh goal region s hf h0
    rintro b k a' he
    cases he
    rcases key with _|(_|⟨x,y⟩)
    · exact baked_ok hL hx j
    · exact baked_ok hL hx j
    · exact ⟨.this,rfl,trivial⟩
  | false =>
    obtain ⟨_,h1,h2⟩ := hh
    obtain ⟨z,sur,sf,he,cert⟩ := prepare_total hL hc hx ha h1 h2 offer key a
    simp only [he,Bool.false_eq_true,ite_false]
    exact invoke_total pR qR h1 h2 cert goal region s hf h0


theorem total_compose (ha : Axis10 p)
    (pR : RunKeepsE (env L j) (run L j mode k offer) p)
    (qR : ∀ v, RunKeepsE (env L j) (run L j mode k v) q) :
    RunKeepsE (env L j) (run L j mode (k+1) offer) (.n7 p q) := by
  intro hh goal region s hf h0
  obtain ⟨v,hv⟩ := layOf_some p offer ha
  obtain ⟨-,hhp,hhq⟩ := hh
  simp only [run,step,hv]
  refine Ret.bind (qR v hhq goal region s hf h0) fun nex s1 P1 => ?_
  refine (pR hhp nex.goal region s1 P1.1.fresh (GoalPre.next P1.1.need P1.1.th)).mono fun r s2 P2 => ?_
  exact ⟨P2.1.seq hf P1.1.keeps P1.1.retire P1.1.origin P1.1.originW P1.1.need.old
      (fun x hx => P1.1.regOrigin x hx),
    P2.2.seq P1.1.keeps.g.keep.bo (fun t ht => by rw [goalTh_next ht]; exact P1.2.1)
      (fun t ht => by rw [goalTh_next ht]; exact P1.2.2)⟩

theorem total_mean (hL : Valid L) (hx : ∃ m, realOf L.code who = some m)
    (pR : RunKeepsE (env L j) (run L j mode k offer) p)
    (qR : RunKeepsE (env L j) (run L j mode k offer) q) (body : Noun) (key : Option Noun) :
    RunKeepsE (env L j) (run L j mode (k+1) offer) (.mean p who q body key) := by
  intro hh goal region s hf h0
  simp only [run,step]
  split
  · obtain ⟨hp,hq⟩ := hh
    exact runKeepsE_n11d (tag := Tag.mean) (body := body) (sndOK_sndOf _) pR.toR qR
      ⟨orB_some ⟨_,rfl⟩ (orB_some hp.some hq.some),hp,hq⟩ goal region s hf h0
  · exact runKeepsE_mean (b := who) (body := body) (k := key) (sndOK_sndOf _)
      (fun _ => baked_ok hL hx j) pR.toR qR.toR hh goal region s hf h0


theorem Closed.left {n : Nomm} {other : List Bell} (hc : Closed L n)
    (h : callB n = callB p ++ other) : Closed L p :=
  fun x hx => hc x (h.symm ▸ List.mem_append_left _ hx)

theorem Closed.right {n : Nomm} {other : List Bell} (hc : Closed L n)
    (h : callB n = other ++ callB q) : Closed L q :=
  fun x hx => hc x (h.symm ▸ List.mem_append_right _ hx)

theorem Closed.direct {n : Nomm} (hc : Closed L n) (h : callB n = who :: (callB p ++ callB q)) :
    (∃ m, realOf L.code who = some m) ∧ Closed L p ∧ Closed L q := by
  unfold Closed at hc
  rw [h] at hc
  exact ⟨hc who List.mem_cons_self,
    fun x hx => hc x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)),
    fun x hx => hc x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))⟩

theorem Closed.three {r : Nomm} (hc : Closed L (.n6 p q r)) :
    Closed L p ∧ Closed L q ∧ Closed L r :=
  ⟨fun x hx => hc x (List.mem_append_left _ hx),
    fun x hx => hc x (List.mem_append_right _ (List.mem_append_left _ hx)),
    fun x hx => hc x (List.mem_append_right _ (List.mem_append_right _ hx))⟩

theorem total (hL : Valid L) (hm : Memo L j c) (mode : Bool)
    (n : Nomm) (ha : Axis10 n) (hc : Closed L n) (k : Nat) (hk : nsz n ≤ k) (v : Lay) :
    RunKeepsE (env L j) (run L j mode k v) n := by
  have hs := sndOK_sndOf (codeTabOf L.code).nomm
  induction k generalizing n v with
  | zero => cases n <;> simp [Total.nsz] at hk
  | succ k ih =>
    cases n <;> simp only [Total.nsz] at hk
    case n2 p q info =>
      rcases info with _ | ⟨b,key,a⟩
      · have hp := ih p ha.1 (hc.left rfl) (by omega) v
        have hq := ih q ha.2 (hc.right rfl) (by omega) v
        exact runKeepsE_n2i (snd := sndOf (codeTabOf L.code).nomm) hp.toR hq.toR
      · obtain ⟨hx,cp,cq⟩ := hc.direct (who := b) (p := p) (q := q) rfl
        exact total_call hL hm hx ha.1 (ih p ha.1 cp (by omega) v).toR (ih q ha.2 cq (by omega) v).toR key a
    case mean p b q body key =>
      obtain ⟨hx,cp,cq⟩ := hc.direct (who := b) (p := p) (q := q) rfl
      exact total_mean hL hx (ih p ha.1 cp (by omega) v) (ih q ha.2 cq (by omega) v) body key
    case n7 p q =>
      exact total_compose ha.1 (ih p ha.1 (hc.left rfl) (by omega) v)
        (ih q ha.2 (hc.right rfl) (by omega))
    all_goals
      intro hh goal region s hf h0
      simp only [run,step]
    case n0 ax => exact runKeepsE_n0 _ _ _ ax hh goal region s hf h0
    case n1 x => exact runKeepsE_n1 _ _ _ x hh goal region s hf h0
    case n3 p => exact runKeepsE_n3 (ih p ha hc (by omega) v) hh goal region s hf h0
    case n4 p => exact runKeepsE_n4 (ih p ha hc (by omega) v) hh goal region s hf h0
    case cons p q =>
      exact runKeepsE_cons (ih p ha.1 (hc.left rfl) (by omega) v).toR
        (ih q ha.2 (hc.right rfl) (by omega) v).toR hh goal region s hf h0
    case n5 p q =>
      exact runKeepsE_n5 (ih p ha.1 (hc.left rfl) (by omega) v).toR
        (ih q ha.2 (hc.right rfl) (by omega) v).toR hh goal region s hf h0
    case n6 p q r =>
      obtain ⟨cp,cq,cr⟩ := hc.three
      exact runKeepsE_n6 (lerfOK ha.2.1 ha.2.2) (ih p ha.1 cp (by omega) v).toR
        (ih q ha.2.1 cq (by omega) v).toR (ih r ha.2.2 cr (by omega) v).toR hh goal region s hf h0
    case n10 a p q =>
      exact runKeepsE_n10 ha.1 (ih p ha.2.1 (hc.left rfl) (by omega) v).toR
        (ih q ha.2.2 (hc.right rfl) (by omega) v).toR hh goal region s hf h0
    case n11s tag q body =>
      exact runKeepsE_n11s hs (ih q ha hc (by omega) v) hh goal region s hf h0
    case n11d tag p q body =>
      exact runKeepsE_n11d hs (ih p ha.1 (hc.left rfl) (by omega) v).toR
        (ih q ha.2 (hc.right rfl) (by omega) v) hh goal region s hf h0
    case n12 p q =>
      exact runKeepsE_n12 (ih p ha.1 (hc.left rfl) (by omega) v).toR
        (ih q ha.2 (hc.right rfl) (by omega) v).toR hh goal region s hf h0

end
end Formalization.Link.Workers.Run
