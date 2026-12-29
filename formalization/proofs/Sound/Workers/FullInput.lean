import proofs.Sound.Workers.Escape
import proofs.Sound.Compile.FinDetCover
namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
open RunSpec
variable {l : Masks} {N M K : Needs} {lib : Lib} {τ : Type} {ν : τ → Needs} {st : τ}
  {a b r : Tone} {t tm : Trace} {F : Frame → Frame}
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Lazy
variable {libS : Lib} [LibAt libS] {gul : Noun} {σ : Type}
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}
set_option maxHeartbeats 650000
variable {str z : Straight TM} {vs ws : List Noun} {env : CallEnv} {n : Nomm} {x f : Noun}
  {P : Noun → Prop}
open Drv Total

theorem Complete.norm {d : NeedOrd} (h : Complete d) : NormO d ∧ d ≠ .none := by
  induction h with
  | leaf => exact ⟨trivial,by intro e; cases e⟩
  | pair _ _ ih jh => exact ⟨⟨fun he => ih.2 he.1,ih.1,jh.1⟩,by intro e;cases e⟩

theorem Complete.eq {d : NeedOrd} (h : Complete d) {y : Noun} (ha : agO d x y) : x = y := by
  induction h generalizing x y with
  | leaf => exact ha
  | pair _ _ ih jh =>
    rcases ha with e|⟨_,_,_,_,rfl,rfl,h₁,h₂⟩
    · exact e
    rw [ih h₁,jh h₂]

def FullInput (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) : Prop :=
  ∀ b n d, code b = some n → need b = some d → ∀ x y, SkaModel.Fits b.less x →
    SkaModel.Fits b.less y → agO d x y → x = y

theorem FullInput.of_baked (h : ∀ b n d, code b = some n → need b = some d →
    sockNorm b.less = true ∧ ∃ t, Complete t ∧ bakeNeedOrd t b.less = some d) :
    FullInput code need := by
  intro b n d hn hd x y hx hy ha
  obtain ⟨norm,t,ht,he⟩ := h b n d hn hd
  exact ht.eq (bake_agO _ _ _ _ _ ht.norm.1 norm he hx hy ha)

theorem FullInput.reb (h : FullInput code need) {b : Bell} {d : NeedOrd} {y : Noun}
    (hn : code b = some n) (hd : need b = some d) (hx : SkaModel.Fits b.less x)
    (hr : Reb d b.less x y) : x = y :=
  h _ _ _ hn hd _ _ hx (hr.fits hx) (agO_of_sameOn _ _ _ hr.sameOn)

theorem FullInput.det (h : FullInput code need) : NeedDet (gul := gul) code need := by
  intro b n d x y t m r hn hd hx hr he
  rw [← h.reb hn hd hx hr]
  exact ⟨_,he,rfl⟩

theorem FullInput.detT (h : FullInput code need) : NeedDetT (gul := gul) code need := by
  intro b n d x y t m hn hd hx hr he
  rw [← h.reb hn hd hx hr] at he
  exact ⟨_,he⟩

theorem FullInput.detS (h : FullInput code need) : NeedDetS (gul := gul) code need := by
  intro b n d x y t m r hn hd hx hr he
  rw [← h.reb hn hd hx hr]
  exact ⟨_,_,he,ToneSame.refl _⟩

theorem FullInput.bell (h : FullInput code need) : BellMAll code need := by
  intro g k b n d hn hd x y t t' r hx hy ha ht he
  rw [← h _ _ _ hn hd _ _ hx hy ha]
  rw [minkF_trace] at he ⊢
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp he
  rw [hq,Option.map_some]
  refine ⟨_,rfl,?_⟩
  cases q with
  | zero | one => exact .refl _
  | two tr => exact .two (.append (Forall2.refl' FrameSame.refl tr) ht)
