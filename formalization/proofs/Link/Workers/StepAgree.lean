import proofs.Link.Workers.Model
import proofs.Sound.Compile.FinEnvCong
namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 550000
open Lazy SkaModel.RunSpec SkaModel.Raw
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {t : NeedOrd}
variable {libS : Lib} [LibAt libS] {gul : Noun}
open SkaModel.QRet Drv PokeM
variable {n : Nomm}

theorem step_agree {bs : List Bell} {E E' : CallEnv} {snd snd' : Nomm → NeedOrd → Bool}
    {R R' : RunFn} (H : Drv.CallAgree bs E E' snd snd')
    (R0 : ∀ n, (∀ a ∈ callB n, a ∈ bs) → R' n = R n)
    (nm : Nomm) : (∀ a ∈ callB nm, a ∈ bs) → stepS E' snd' R' nm = stepS E snd R nm := by
  cases nm with
  | cons p q =>
    intro h
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := R0 p hp'
    have hq := R0 q hq'
    have hcp := pastL_agree (S := LS) (Map := TM) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    have hcq := pastL_agree (S := LS) (Map := TM) q (hinted_agree q fun b hb => H.cod b (hq' b hb))
    funext goal region
    simp only [stepS]
    simp only [hp, hq, hcp, hcq]
  | n0 ax =>
    intro h
    funext goal region
    simp only [stepS]
  | n1 k =>
    intro h
    funext goal region
    simp only [stepS]
    cases goal <;> rfl
  | n2 p q info =>
    intro h
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k, a⟩ := bk; simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by
      cases info with
      | none => simp [callB, hx]
      | some bk => obtain ⟨c, k, a⟩ := bk; simp [callB, hx])
    have hp := R0 p hp'
    have hq := R0 q hq'
    funext goal region
    simp only [stepS]
    rw [hp, hq, callLS_agree _ _ p q info (hinted_agree p fun b hb => H.cod b (hp' b hb)) (fun b k a e => by
      subst e
      have hb : b ∈ bs := h b (by simp [callB])
      exact ⟨H.need b hb, H.sure b hb, H.pure b hb, H.ring b hb,
        fun nd => H.sof a p q b nd hb hp' hq'⟩)]
  | n3 p =>
    intro h
    have hp := R0 p (fun x hx => h x (by simp [callB, hx]))
    funext goal region
    simp only [stepS]
    simp only [hp]
  | n4 p =>
    intro h
    have hp := R0 p (fun x hx => h x (by simp [callB, hx]))
    funext goal region
    simp only [stepS]
    simp only [hp]
  | n5 p q =>
    intro h
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := R0 p hp'
    have hq := R0 q hq'
    have hcp := pastL_agree (S := LS) (Map := TM) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    funext goal region
    simp only [stepS]
    simp only [hp, hq, hcp]
  | n6 p q r =>
    intro h
    have hp := R0 p (fun x hx => h x (by simp [callB, hx]))
    have hq := R0 q (fun x hx => h x (by simp [callB, hx]))
    have hr := R0 r (fun x hx => h x (by simp [callB, hx]))
    funext goal region
    simp only [stepS]
    simp only [hp, hq, hr]
  | n7 p q =>
    intro h
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := R0 p hp'
    have hq := R0 q (fun x hx => h x (by simp [callB, hx]))
    funext goal region
    simp only [stepS]
    simp only [hp, hq]
  | n10 a v q =>
    intro h
    have hv' : ∀ x ∈ callB v, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hv := R0 v hv'
    have hq := R0 q hq'
    have hcv := pastL_agree (S := LS) (Map := TM) v (hinted_agree v fun b hb => H.cod b (hv' b hb))
    have hcq := pastL_agree (S := LS) (Map := TM) q (hinted_agree q fun b hb => H.cod b (hq' b hb))
    funext goal region
    simp only [stepS]
    simp only [hv, hq, hcv, hcq]
  | n11s tag q body =>
    intro h
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq := R0 q hq'
    have hpi := pastIfL_agree (S := LS) (Map := TM) q (fun nd => H.snd q nd hq')
    funext goal region
    simp only [stepS]
    simp only [hq, hpi]
  | n11d tag hh q body =>
    intro h
    have hh' : ∀ x ∈ callB hh, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hhh := R0 hh hh'
    have hq := R0 q hq'
    have hch := pastL_agree (S := LS) (Map := TM) hh (hinted_agree hh fun b hb => H.cod b (hh' b hb))
    have hpi := pastIfL_agree (S := LS) (Map := TM) q (fun nd => H.snd q nd hq')
    funext goal region
    simp only [stepS]
    simp only [hhh, hq, hch, hpi]
  | n12 p q =>
    intro h
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hp := R0 p hp'
    have hq := R0 q hq'
    have hcp := pastL_agree (S := LS) (Map := TM) p (hinted_agree p fun b hb => H.cod b (hp' b hb))
    funext goal region
    simp only [stepS]
    simp only [hp, hq, hcp]
  | mean p b q body k =>
    intro h
    have hp' : ∀ x ∈ callB p, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hq' : ∀ x ∈ callB q, x ∈ bs := fun x hx => h x (by simp [callB, hx])
    have hb : b ∈ bs := h b (by simp [callB])
    have hp := R0 p hp'
    have hq := R0 q hq'
    have hk := meanKonst_agree b (H.konst b hb)
    have hn := H.need b hb
    have hsn : ∀ nd, snd' p nd = snd p nd := fun nd => H.snd p nd hp'
    have hpi := pastIfL_agree (S := LS) (Map := TM) q (fun nd => H.snd q nd hq')
    funext goal region
    simp only [stepS]
    simp only [hp, hq, hk, hn, hsn, hpi]

end
end Formalization.Link.Workers.Run
