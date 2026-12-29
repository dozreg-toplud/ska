import proofs.Link.Entries.Class
import proofs.Sound.Nary.Subject

namespace Formalization.Link.Entries.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Nary
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 180000
open Lazy SkaModel.RunSpec SkaModel.Raw
open AtLayout
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {p q : Nomm}
  {key : Option Noun} {a : Sock} {lay v : Lay} {z : Nary.Entry} {t sur : NeedOrd} {sf : Bool}

theorem lay_supplies (ht : Tree t) (hv : layFits v t = true) {x : Noun} (hx : fitsLay v x = true) :
    hasPartsOrd t x = true := by
  induction ht generalizing v x with
  | empty | leaf => rfl
  | pair _ _ ih jh =>
    cases v <;> try contradiction
    cases x <;> try contradiction
    exact Bool.and_eq_true_iff.mpr ⟨ih (Bool.and_eq_true_iff.mp hv).1 (Bool.and_eq_true_iff.mp hx).1,
      jh (Bool.and_eq_true_iff.mp hv).2 (Bool.and_eq_true_iff.mp hx).2⟩

def chosenMode : Nary.Entry → Bool
  | .mono => true
  | .nary _ => false

theorem select_cases {shape baked : NeedOrd} {k : Sock}
    (h : route key v shape baked sur k = some z) :
    z = .mono ∨ z = .nary baked ∧ plainKey key := by
  have aux (e : choose v shape baked sur k = some z) : z = .mono ∨ z = .nary baked := by
    unfold choose at e
    split at e
    · split at e
      · cases e; exact .inr rfl
      · obtain ⟨y,_,he⟩ := Option.map_eq_some_iff.mp e
        cases y <;> simp_all
    · cases e; exact .inl rfl
  cases key with
  | none => exact (aux h).imp_right fun e => ⟨e,.inl rfl⟩
  | some k =>
    cases k with
    | atom n => exact (aux h).imp_right fun e => ⟨e,.inr ⟨n,rfl⟩⟩
    | cell l r => cases h; exact .inl rfl

variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
variable {ans : CallAns} {gul : Noun} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}

theorem supply (hen : EnvOK (gul := gul) (env L j) snd code)
    (h : prepareArgs L j p q lay b key a = some (z,sur,sf)) :
    (sf = false ∧ CallNeedOKA (subject lay) ans gul (env L j) code b a p q (chosenMode z) z.need ∧
      (z = .mono ∨ plainKey key)) ∨
    (sf = true ∧ z = .nary z.need ∧ plainKey key ∧ (env L j).need b = some z.need ∧
      (env L j).sure b = sur ∧ (env L j).sof a p q b z.need = true) := by
  simp only [prepareArgs,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨v,hv,shape,hp,t,ht,u,hr,d,hd,m,hm,i,hi,k,hk,rfl,rfl,rfl⟩ := h
  rcases select_cases hd with rfl | ⟨rfl,hkey⟩
  · exact .inl ⟨rfl,CallNeedOKA.whole hen (hen.sofThis _ _ _ _),.inl rfl⟩
  have H : (env L j).need b = some t := ht
  have hs : (env L j).sure b = u := by simp [env,hr]
  have hf : (env L j).sof a p q b t = (!cellSound a t && (m || i || k)) := by
    change (!cellSound a t && (orB (needSoft t ((env L j).sure b) b.less)
      (orB (hinted (codeTabOf L.code).pure p) (hinted (codeTabOf L.code).pure q))).getD true) = _
    rw [hs]; change needSoft t u b.less = some m at hm
    rw [hm,hi,hk]
    cases m <;> cases i <;> cases k <;> rfl
  cases fit : layFits v t
  · have e : softResult v (.nary t) a m i k = (env L j).sof a p q b t := by
      simp [softResult,Nary.Entry.reads,Nary.Entry.need,fit,hf]
    rw [e]
    cases he : (env L j).sof a p q b t
    · exact .inl ⟨rfl,CallNeedOKA.ofNeed hen H he,.inr hkey⟩
    · exact .inr ⟨rfl,rfl,hkey,H,hs,he⟩
  · refine .inl ⟨by simp [softResult,Nary.Entry.reads,fit],?_,.inr hkey⟩
    refine ⟨hen.nolax _ _ H, .inl ?_, ?_, ?_⟩
    · intro x n tr y he _
      exact lay_supplies (env_tree L j b t H) fit (law_layOf code p lay v x.val y n tr hv x.property he)
    · intro hns _ σ O n k hO m nb hnb x hx hbad tr r ha
      exact hO.sure m b t H hns (hen.sure _ _ H hns) nb hnb x hx hbad tr r ha
    · intro σ O n hO st nb x vals tr r hnb hx hv ha
      exact hO.args st b nb x vals tr r n (Nat.lt_succ_self n) hnb hx (by rw [H]; exact hv) ha

end
end Formalization.Link.Entries.Run
