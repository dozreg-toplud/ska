import proofs.Link.Entries.SoundEnv
import proofs.Sound.Nary.FullInput
import proofs.Sound.Compile.FinPureStatic
import proofs.Sound.Backward.BwdEnvRead

namespace Formalization.Link.Entries.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Nary
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 550000
open Lazy SkaModel.RunSpec SkaModel.Raw
open AtLayout
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {t : NeedOrd}
variable {libS : Lib} [LibAt libS] {gul : Noun}
open SkaModel.QRet Drv PokeM
variable {n : Nomm}

theorem pure_flag (hP : InvPS (gul := gul) L) (b : Bell)
    (hb : (codeTabOf L.code).pure b = some true) : PureBellN (codeTabOf L.code).nomm b := by
  rw [Shape.codeTab_nomm]
  have he : (codeTabOf L.code).pure = flagX L := by
    funext x
    show ((L.code.1 x).map fun e => (e.nomm, e.flags)).map (fun e => e.2.1) = ((L.code.1 x).map (·.flags)).map (·.1)
    cases L.code.1 x <;> rfl
  rw [he] at hb
  obtain ⟨⟨pu,tot⟩,h,e⟩ := Option.map_eq_some_iff.mp hb
  change pu = true at e
  subst pu
  exact hP.static b tot h

theorem pure_total (hP : InvPS (gul := gul) L) (j : JX FinMap Total.Regs) :
    PureOKT (gul := gul) (env L j) (codeTabOf L.code).nomm := by
  intro b nb hb hnb x hx tr
  have h : (codeTabOf L.code).pure b = some true := by
    rcases hb with hb|hb
    · change ((codeTabOf L.code).pure b).getD false = true at hb
      cases he : (codeTabOf L.code).pure b with
      | none => rw [he] at hb; cases hb
      | some v => rw [he] at hb; cases hb; rfl
    · exact hb
  obtain ⟨v,ev⟩ := (pure_flag hP b h).ev hnb hx gul tr
  obtain ⟨m,hm⟩ := ev.exists
  exact ⟨m,v,hm⟩

theorem drop_total (hP : InvPS (gul := gul) L) :
    ShEnvT (gul := gul) (Shape.dropEnv (codeTabOf L.code)) where
  hc := code_ok hP.invP
  pure := fun b hb nb hn x hx tr => (pure_flag hP b hb).ev hn hx gul tr
  sure := by
    intro b nb hnb
    simp only [Shape.dropEnv,Shape.envS,Shape.dropSure]
    exact sureReadAtT_none (gul := gul) _ b (norm_bell hP.invP hnb) nb hnb
  nolax := by
    intro b nd hn
    change some NeedOrd.this = some nd at hn
    cases hn; rfl

theorem sure_total (hP : InvPS (gul := gul) L) (j : JX FinMap Total.Regs) :
    SureReadT (gul := gul) (env L j) (codeTabOf L.code).nomm := by
  intro b nb hnb x hx z a h1 h2 t
  have hn := norm_bell hP.invP hnb
  change sureAt z ((localSureFor L j b).getD .none) b.less = some true at h1
  cases hs : localSureFor L j b with
  | none =>
    rw [hs] at h1
    exact sureReadAtT_none (gul := gul) _ b hn nb hnb x hx z a h1 h2 t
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
      have hc := code_ok hP.invP
      have hA := inlined_annot hP.invP hin
      obtain ⟨r,ev,hout⟩ := runShape_sureT (drop_total hP) hrun ⟨_,_,hA,hx⟩ hnot t
      rcases hout with rfl|⟨_,_,hlack⟩
      · exact (nomm_agree libT gul _ hc (hc b nb hnb) hx t _).mp
          ((nomm_agree libT gul _ hc hA hx t _).mpr ev.exists)
      · exact hlack.elim

theorem konst_env (hP : InvPS (gul := gul) L) (j : JX FinMap Total.Regs) :
    KonstE libT (env L j) (codeTabOf L.code).nomm := by
  rintro b v trap hk ⟨nb,hb⟩ hf ⟨t,ht⟩
  change (meanKonstC (codeTabOf L.code) b).getD Option.none = some v at hk
  have he : meanKonstC (codeTabOf L.code) b = some (some v) := by
    cases e : meanKonstC (codeTabOf L.code) b <;> rw [e] at hk <;> cases hk
    rfl
  exact mackRel_of_konst (code_ok hP.invP) (pure_flag hP) (norm_bell hP.invP hb)
    (meanKonstC_meanKonstF _ _ _ he) hb hf ht

theorem complete_env (hP : InvP (gul := gul) L) (j : JX FinMap Total.Regs) :
    FullInput (codeTabOf L.code).nomm (env L j).need := by
  apply FullInput.of_baked
  intro b n d hn hd
  refine ⟨norm_bell hP hn,?_⟩
  change bakedFor L j b = some d at hd
  unfold bakedFor shapeFor at hd
  obtain ⟨t,ht,he⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨m,_,hp⟩ := Option.bind_eq_some_iff.mp ht
  refine ⟨_,?_,he⟩
  unfold inputShape at hp
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp hp
  cases eq
  exact shape_tree _ _ _ _

theorem calls_total (hP : InvPS (gul := gul) L) (hL : Valid L) (j : JX FinMap Total.Regs) :
    SoundCalls (gul := gul) (env L j) (codeTabOf L.code).nomm := by
  have h := complete_env hP.invP j
  exact ⟨h.det,h.detT,h.detS,pure_total hP j,sure_total hP j,
    (hL.stat j (sndOf (codeTabOf L.code).nomm)).bell⟩

theorem frames_total (hP : InvPS (gul := gul) L) (hL : Valid L) (j : JX FinMap Total.Regs)
    {N : Needs} (hN : ∀ a nd, (env L j).need a = some nd → N a false = some nd) :
    @MeanFrames _ (standH libT N) (standHO libT N) (Stands libT N) (blurStandH libT N)
      (env L j) (codeTabOf L.code).nomm :=
  meanFrames_standH (konst_env hP j) (fun _ _ e => e) hN (calls_total hP hL j).bell
    (code_ok hP.invP) (complete_env hP.invP j).det (complete_env hP.invP j).detT
