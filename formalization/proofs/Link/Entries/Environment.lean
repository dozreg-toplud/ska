import proofs.Link.Entries.EntryGraph
import proofs.Sound.Compile.FinEnvInv
import proofs.Sound.Compile.FinEnvFields
import proofs.Sound.Run.RunEmptyTable

namespace Formalization.Link.Entries.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Nary
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c d : CacheX} {b : Bell}
    {mode : Bool} {n : Nomm} {t : NeedOrd} {nx : NextL LS} {s : GenSf TM}

theorem known_of_model (he : Cold.model L j b = some n) : ∃ m, realOf L.code b = some m := by
  unfold Cold.model at he
  cases h : Cold.depth L with
  | zero => rw [h,inlinedM] at he; contradiction
  | succ i =>
    rw [h,inlinedM] at he
    obtain ⟨m,hm,-⟩ := Option.bind_eq_some_iff.mp he
    exact ⟨m,hm⟩

theorem known_of_need (he : (env L j).need b = some t) :
    (∃ m, realOf L.code b = some m) ∧ ShapeOK t := by
  simp only [env,bakedFor,shapeFor,Option.bind_eq_some_iff] at he
  obtain ⟨a,⟨m,hm,_⟩,ha⟩ := he
  exact ⟨known_of_model hm,snormO_shapeOK _ (bakeNeedOrd_norm _ _ _ ha)⟩

theorem noLax_sure (L j b) : sureNoLax ((env L j).sure b) = true := by
  rw [Drv.sureNoLax_eq]
  change ordNoLax ((localSureFor L j b).getD .none) = true
  cases he : localSureFor L j b with
  | none => rfl
  | some x =>
    simp only [localSureFor,bind,Option.bind_eq_some_iff] at he
    obtain ⟨m,_,he⟩ := he
    split at he
    · obtain ⟨⟨l,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp he
      exact Drv.nl_sureOfS h
    · contradiction

theorem Valid.stat (hL : Valid L) (j : JX FinMap Total.Regs) (snd) : EnvStat (env L j) snd where
  sof := Drv.sofTestS_sof (env L j).cod (env L j).sure
  sofThis := Drv.sofTestS_this (env L j).cod (env L j).sure
  nolax := by
    intro x r hx
    obtain ⟨_,h⟩ := known_of_need hx
    clear hx
    induction r with
    | none | this => rfl
    | lax => cases h
    | pair _ _ ih jh | both _ _ ih jh => exact Bool.and_eq_true_iff.mpr ⟨ih h.2.1,jh h.2.2⟩
  surNoLax := fun x _ _ => noLax_sure L j x
  bell := by
    intro x r hx
    obtain ⟨m,hm⟩ := (known_of_need hx).1
    exact scan_less hL.inv x m hm

end
end Formalization.Link.Entries.Run
