import proofs.Link.Workers.Cases
import proofs.generated.Link.RunTrap.SecondFact
import proofs.Link.Workers.Total

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {mode : Bool} {k : Nat} {offer : Lay}
    {goal : CGoalL LS} {region : List Nat}

theorem callee_leaf (hL : Valid L) (pend caller : Noun)
    (b : Bell) (gg : Comp.Gen TM) (soft : TM SoftCall) (sofp : TM SoftPart) (c : CacheX) (n : NeedOrd)
    (hd : gg.drop = false) (hc : Memo L j c) (hn : (env L j).need b = some n) :
    ArmGrow changed (Memo L j) fixed excluded (readM fun _ => (env L j).need b)
      (⟨gg,soft,sofp⟩ : GenSf TM) c (n,⟨gg,soft,sofp⟩) (fun d => ∀ gul tr,
        minkR libP gul tr (C Gen.RunTrap.formula4
          (C b.toNoun (door ⟨gg,soft,sofp⟩ (cacheNoun c) (args L j pend) caller))) Gen.RunTrap.formula4 =
          some (Tone.zero (C n.toNoun (state ⟨gg,soft,sofp⟩ (cacheNoun d))))) := by
  have h := hn
  simp only [env,bakedFor,planFor,Option.bind_eq_some_iff] at h
  obtain ⟨t,⟨m,hm,ht⟩,hb⟩ := h
  obtain ⟨d,hv,hf,_,hp⟩ := fetch b hL.inside hc.plans hm ht hL.inv
  refine ⟨d,[],⟨hf.mono,hf.nary,hf.live⟩,⟨hv,fun x y he => hc.reads x y (hf.sure ▸ he)⟩,
    ⟨by simp [readM,hn],fun _ he => False.elim he⟩,?_⟩
  have eq : calleeFol = Gen.RunTrap.formula4 := by
    unfold calleeFol plainBody calleeArm battery; kernel_rfl
  rw [← eq]
  exact fun gul tr => minkR_of_nock libP gul tr
    (callee_live (cacheNoun c) caller b pend (g := ⟨gg,soft,sofp⟩) hd (hp _ _ _) hb)

theorem mean_split (hL : Valid L) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (key : Option Noun)
    (hs : Static L (.mean p b q body key)) (hk : meanKonstC (codeTabOf L.code) b = some none)
    (hp : Linked L j false k offer p) (hq : Linked L j false k offer q) :
    LinkedAt L j false offer (.mean p b q body key) goal region
      (commonStep L j false k offer (.mean p b q body key) goal region) := by
  intro c g nx u hc hd he pend caller
  apply result
  unfold frame
  rw [runFol_eq]
  exact Gen.RunTrap.«s6/comp/$/run/$/^0@worker-mean-split».link_continuation libP
    (bat := battery) (pay := pay (args L j pend) caller) (sofs := A 0) (offerN := layNoun offer)
    p b q body key goal region (layer₂ _ _) (layer₁ _ _) rfl (lib_at _ _)
    changed (Memo L j) fixed excluded laws (fun _ => env L j) () (same L j)
    (sndOf (codeTabOf L.code).nomm) (fun _ => run L j false k offer)
    (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ => inferInstance) (codeTabOf L.code) j.cole
    (code_at _ _ _ _) (calls_at _ _ _ _) rfl rfl hL.less rfl (konst L j) rfl hs.sound hs.means
    (callee_leaf hL pend caller) hk (hp.cont pend caller) (hq.cont pend caller)
    g.g g.soft g.sofp c (nx,u) _ _ _ _ (fits_run g _ _ _ hd) hd hc he rfl rfl rfl rfl (A 0) []
    (Result L j c nx u) (fun d _ hkeep hm _ => ⟨d,hm,hkeep,rfl⟩)

theorem mean_mono (hL : Valid L) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (key : Option Noun)
    (hs : Static L (.mean p b q body key)) (hk : meanKonstC (codeTabOf L.code) b = some none)
    (h11 : Linked L j true k offer (.n11d Tag.mean p q body)) :
    LinkedAt L j true offer (.mean p b q body key) goal region
      (run L j true k offer (.n11d Tag.mean p q body) goal region) := by
  intro c g nx u hc hd he pend caller
  apply result
  unfold frame
  rw [runFol_eq]
  exact Gen.RunTrap.«s6/comp/$/run/$/^0@worker-mean-mono».link_continuation libP
    (bat := battery) (pay := pay (args L j pend) caller) (sofs := A 0) (offerN := layNoun offer)
    p b q body key (.n11d Tag.mean p q body) goal region (layer₂ _ _) (layer₁ _ _) rfl (lib_at _ _)
    changed (Memo L j) fixed excluded laws (fun _ => env L j) () (same L j)
    (sndOf (codeTabOf L.code).nomm) (fun _ => run L j true k offer)
    (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ => inferInstance) (codeTabOf L.code) j.cole
    (code_at _ _ _ _) (calls_at _ _ _ _) rfl rfl hL.less rfl (konst L j) rfl hs.sound hs.means
    hk rfl (h11.cont pend caller)
    g.g g.soft g.sofp c (nx,u) _ _ _ _ (fits_run g _ _ _ hd) hd hc he rfl rfl rfl rfl (A 0) []
    (Result L j c nx u) (fun d _ hkeep hm _ => ⟨d,hm,hkeep,rfl⟩)

theorem mean_link (hL : Valid L) (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (key : Option Noun)
    (hs : Static L (.mean p b q body key)) (hs' : Static L (.n11d Tag.mean p q body))
    (hp : Linked L j mode k offer p) (hq : Linked L j mode k offer q) :
    Linked L j mode (k+1) offer (.mean p b q body key) := by
  obtain ⟨_|x,hk⟩ := hs.means b (by simp [meanB])
  · cases mode with
    | false => exact fun _ _ => mean_split hL p b q body key hs hk hp hq
    | true =>
      have h11 : Linked L j true (k+1) offer (.n11d Tag.mean p q body) :=
        fun _ _ => case_hint_dynamic hL Tag.mean p q body hs' hp hq
      intro goal region
      simp only [run,step,konst L j b _ hk,Option.isNone_none,Bool.and_self,ite_true]
      exact mean_mono hL p b q body key hs hk h11
  · intro goal region
    simp only [run,step,konst L j b _ hk,Option.isNone_some,Bool.and_false,Bool.false_eq_true,ite_false]
    exact case_mean_const hL p b q body key x hs hk hp hq

end
end Formalization.Link.Workers.Run
