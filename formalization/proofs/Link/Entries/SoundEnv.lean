import proofs.Link.Entries.Law
import proofs.Sound.Compile.FinQRetPure
import proofs.Sound.Compile.FinShapeTop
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
variable {libS : Lib} [LibAt libS]
variable {blQ : Type} {blT : Frame → blQ} {blO : Frame → Frame} {blG : Trace → Prop} [BlurAt blT blO blG]
variable {ans : CallAns} {gul : Noun} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
open SkaModel.QRet Drv PokeM
variable {n : Nomm}

theorem pure_env (hP : InvP (gul := gul) L) (j : JX FinMap Total.Regs) :
    PureOK (gul := gul) (env L j) (codeTabOf L.code).nomm := by
  have hp := pureTab_of_sound (T := tab0X L j) (gul := gul) hP.sound (fun _ => rfl)
  intro b nb hb
  change ((codeTabOf L.code).pure b).getD false = true ∨ (codeTabOf L.code).pure b = some true at hb
  have he : (codeTabOf L.code).pure = flagX L := by
    funext x
    show ((L.code.1 x).map fun e => (e.nomm, e.flags)).map (fun e => e.2.1) = ((L.code.1 x).map (·.flags)).map (·.1)
    cases L.code.1 x <;> rfl
  rw [he] at hb
  rw [Shape.codeTab_nomm]
  exact hp b nb hb

theorem code_ok (hP : InvP (gul := gul) L) : CodeOK libT (codeTabOf L.code).nomm := by
  rw [Shape.codeTab_nomm]
  exact hP.invK.codeOKS.toCodeOK

theorem inlined_annot (hP : InvP (gul := gul) L) (h : Cold.model L j b = some n) :
    Annot libT (codeTabOf L.code).nomm (SkaModel.Fits b.less) b.fol n := by
  rw [Shape.codeTab_nomm]
  exact inlinedM_annot (T := tab0X L j) (Cold.order L j) hP.invK.codeOKS (Cold.depth L) b n h

theorem norm_bell (hP : InvP (gul := gul) L) (h : (codeTabOf L.code).nomm b = some n) :
    sockNorm b.less = true := by
  rw [Shape.codeTab_nomm] at h
  exact sockNorm_of_normSock (hP.invK.invB.bellNorm _ _ h)

theorem drop_sound (hP : InvP (gul := gul) L) (j : JX FinMap Total.Regs) :
    ShEnv (gul := gul) (Shape.dropEnv (codeTabOf L.code)) where
  hc := code_ok hP
  pure := fun b hb nb hnb => pure_env hP j b nb (.inr hb) hnb
  sure := fun b nb hnb => sureReadAt_none (gul := gul) (codeTabOf L.code).nomm b (norm_bell hP hnb) nb hnb
  nolax := by
    intro b nd hn
    change some NeedOrd.this = some nd at hn
    cases hn
    rfl

theorem sure_summary (hP : InvP (gul := gul) L) (j : JX FinMap Total.Regs) :
    SureRead (gul := gul) (env L j) (codeTabOf L.code).nomm := by
  intro b nb hnb x hx z a h1 h2 m t r hr
  have hn := norm_bell hP hnb
  change sureAt z ((localSureFor L j b).getD .none) b.less = some true at h1
  cases hs : localSureFor L j b with
  | none =>
    rw [hs] at h1
    exact sureReadAt_none (gul := gul) _ b hn nb hnb x hx z a h1 h2 m t r hr
  | some sur =>
    rw [hs] at h1
    change sureAt z sur b.less = some true at h1
    unfold localSureFor at hs
    cases hl : b.less with
    | void => simp [hl] at hs
    | mk cape d =>
      simp only [hl,bind,Option.bind_eq_some_iff] at hs
      obtain ⟨n,hin,⟨l,st⟩,hrun,hss⟩ := hs
      have hnot : ¬ HasS l.sure x :=
        sureOfS_read (s := l.sure) (d := d) hss (by rw [← hl]; exact hn) (by rw [← hl]; exact hx)
          (by rw [← hl]; exact h1) h2
      have hc := code_ok hP
      have hA := inlined_annot hP hin
      have hmk := (nomm_agree libT gul _ hc (hc b nb hnb) hx t r).mpr ⟨m,hr⟩
      obtain ⟨m',hm'⟩ := (nomm_agree libT gul _ hc hA hx t r).mp hmk
      rcases runShape_sure (drop_sound hP j) hrun ⟨_,_,hA,hx⟩ hnot hm' with e | ⟨_,_,hlack⟩
      · exact e
      · exact hlack.elim

theorem sound_env (hL : Valid L) (hP : InvP (gul := gul) L) (j : JX FinMap Total.Regs) :
    EnvOK (gul := gul) (env L j) (sndOf (codeTabOf L.code).nomm) (codeTabOf L.code).nomm := by
  have h := hL.stat j (sndOf (codeTabOf L.code).nomm)
  exact ⟨pure_env hP j,sndOf_sound (gul := gul) _,envOK_sure (sure_summary hP j),
    h.sof,h.nolax,h.sofThis,h.surNoLax,h.bell⟩

end
end Formalization.Link.Entries.Run
