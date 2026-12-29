import proofs.Link.Entries.LocalSure
import proofs.Sound.Compile.FinEnvCong

namespace Formalization.Link.Entries.Body
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open SkaModel.Nary SkaModel.Frame SkaModel.Bake SkaModel.Total SkaModel.RunSpec
open Formalization.Link.Shape

variable {L L' : LongB FinMap} {j j' : JX FinMap Total.Regs} {x : Bell} {v : NeedOrd}
  {lib : Lib} {m : Nomm} {c : CacheX}

theorem drop_agree (hI : InvB lib L)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e)
    (hc : ∀ y, y ∈ callB m → ∃ n, realOf L.code y = some n) :
    Drv.ShapeAgree (callB m) (dropEnv (codeTabOf L.code)) (dropEnv (codeTabOf L'.code)) := by
  have old : ∀ b n, realOf L.code b = some n → realOf L'.code b = some n := by
    intro b n h
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨e,hold b e he,rfl⟩
  have flags : ∀ b n, realOf L.code b = some n →
      (codeTabOf L'.code).flags b = (codeTabOf L.code).flags b := by
    intro b n h
    obtain ⟨e,he,-⟩ := Option.map_eq_some_iff.mp h
    have h' : L'.code.1 b = some e := hold b e he
    change L.code.1 b = some e at he
    change ((L'.code.1 b).map fun e => (e.nomm,e.flags)).map Prod.snd =
      ((L.code.1 b).map fun e => (e.nomm,e.flags)).map Prod.snd
    rw [h',he]
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
  · intro b hb
    obtain ⟨n,hn⟩ := hc b hb
    have eq (a : CodeTab) : a.pure b = (a.flags b).map Prod.fst := by
      simp only [CodeTab.pure,CodeTab.flags,Option.map_map]; rfl
    change (codeTabOf L'.code).pure b = (codeTabOf L.code).pure b
    rw [eq,eq,flags b n hn]
  · intro n nd h
    change soundFar (codeTabOf L'.code).nomm 3 n nd = soundFar (codeTabOf L.code).nomm 3 n nd
    rw [codeTab_nomm,codeTab_nomm]
    exact soundFar_grow old (fun b v hv y hy => Option.isSome_iff_exists.mpr
      (scan_closed hI b v hv y hy)) _ _ _ (fun b hb => Option.isSome_iff_exists.mpr (hc b (h b hb)))
  · intro b hb
    obtain ⟨n,hn⟩ := hc b hb
    change dropKon (codeTabOf L'.code) b = dropKon (codeTabOf L.code) b
    unfold dropKon meanKonstC efFin
    rw [codeTab_nomm,codeTab_nomm,hn,old b n hn]
    simp only [Option.bind_some]
    rw [efGo_congrB (codeTabOf L'.code).flags (codeTabOf L.code).flags n b.less (fun y hy => by
      obtain ⟨v,hv⟩ := scan_closed hI b n hn y hy
      exact flags y v hv)]

theorem LocalSure.scan (h : LocalSure L j x v) (hB : InvB lib L) (hin : CallsIn L.code)
    (hB' : InvB lib L') (hcov' : CallsCover L'.code) (hin' : CallsIn L'.code)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e)
    (j' : JX FinMap Total.Regs) : LocalSure L' j' x v := by
  obtain ⟨n,k,a,l,s,hm,hk,hc,hl,ht⟩ := h
  refine ⟨n,k,a,l,s,Cold.model_scan hB hin hB' hcov' hin' hold hm j',hk,?_,?_,ht⟩
  · intro b hb
    obtain ⟨m,h⟩ := hc b hb
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨e,hold b e he,rfl⟩⟩
  · rw [Drv.runShape_agree (drop_agree hB hold hc) n (fun _ h => h)]
    exact hl

theorem SureCache.scan (h : SureCache L j c) (hB : InvB lib L) (hin : CallsIn L.code)
    (hB' : InvB lib L') (hcov' : CallsCover L'.code) (hin' : CallsIn L'.code)
    (hold : ∀ b e, Treap.get L.code b = some e → Treap.get L'.code b = some e)
    (j' : JX FinMap Total.Regs) : SureCache L' j' c :=
  fun x v he => (h x v he).scan hB hin hB' hcov' hin' hold j'

end Formalization.Link.Entries.Body
