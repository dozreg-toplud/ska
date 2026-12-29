import proofs.Link.Entries.Certified
import proofs.Link.Entries.SureScan
import proofs.Link.Entries.StepAgree
import proofs.Total.NeedKeeps
namespace Formalization.Link.Entries.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Nary
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 550000
open Lazy SkaModel.RunSpec SkaModel.Raw
open Formalization.Link.Shape
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {t : NeedOrd}
variable {libS : Lib} [LibAt libS] {gul : Noun}
open SkaModel.QRet Drv PokeM
variable {n : Nomm}
variable {L' : LongB FinMap} {j' : JX FinMap Total.Regs}


structure Extension (L : LongB FinMap) (j : JX FinMap Total.Regs)
    (L' : LongB FinMap) (j' : JX FinMap Total.Regs) : Prop where
  old : Valid L
  new : Valid L'
  grow : GrowS L j L' j'

namespace Extension
variable (h : Extension L j L' j')
include h

theorem code (he : realOf L.code b = some n) : realOf L'.code b = some n := by
  obtain ⟨e,hget,rfl⟩ := Option.map_eq_some_iff.mp he
  exact Option.map_eq_some_iff.mpr ⟨e,h.grow.code b e hget,rfl⟩

theorem flags (hb : ∃ n, realOf L.code b = some n) :
    (codeTabOf L'.code).flags b = (codeTabOf L.code).flags b := by
  obtain ⟨n,hn⟩ := hb
  obtain ⟨e,he,-⟩ := Option.map_eq_some_iff.mp hn
  have h' : L'.code.1 b = some e := h.grow.code b e he
  change L.code.1 b = some e at he
  change ((L'.code.1 b).map fun e => (e.nomm,e.flags)).map Prod.snd =
    ((L.code.1 b).map fun e => (e.nomm,e.flags)).map Prod.snd
  rw [h',he]

theorem konst (hb : ∃ n, realOf L.code b = some n) :
    (env L' j').konst b = (env L j).konst b := by
  obtain ⟨n,hn⟩ := hb
  simp only [env,meanKonstC,efFin,codeTab_nomm,hn,h.code hn,Option.bind_some]
  rw [efGo_congrB (codeTabOf L'.code).flags (codeTabOf L.code).flags n b.less
    (fun y hy => h.flags (scan_closed h.old.inv b n hn y hy))]

theorem model (hb : ∃ n, realOf L.code b = some n) : Cold.model L' j' b = Cold.model L j b := by
  obtain ⟨m,hm,_⟩ := Cold.model_total h.old.inv h.old.cover h.old.inside hb j
  exact (Cold.model_scan h.old.inv h.old.inside h.new.inv h.new.cover h.new.inside h.grow.code hm j').trans hm.symm

theorem localSure (hb : ∃ n, realOf L.code b = some n) : localSureFor L' j' b = localSureFor L j b := by
  obtain ⟨m,hm,_,hc⟩ := Cold.model_total h.old.inv h.old.cover h.old.inside hb j
  simp only [localSureFor,h.model hb,hm,bind,Option.bind_some,
    runShape_agree (drop_agree h.old.inv h.grow.code hc) m (fun _ h => h)]

theorem agree (cl : ∀ a ∈ callB n, ∃ m, realOf L.code a = some m) :
    Drv.CallAgree (callB n) (env L j) (env L' j')
      (sndOf (codeTabOf L.code).nomm) (sndOf (codeTabOf L'.code).nomm) := by
  have dr := drop_agree h.old.inv h.grow.code cl
  have cod : ∀ a ∈ callB n, (codeTabOf L'.code).pure a = (codeTabOf L.code).pure a := dr.pure
  refine ⟨?_,?_,?_,?_,cod,?_,?_,fun b hb => h.konst (cl b hb)⟩
  · intro b hb
    simp only [env,bakedFor,shapeFor,h.model (cl b hb)]
  · intro b hb
    simp only [env,h.localSure (cl b hb)]
  · intro b hb
    simp only [env,cod b hb]
  · intro b hb
    obtain ⟨_,he⟩ := cl b hb
    obtain ⟨e,he,-⟩ := Option.map_eq_some_iff.mp he
    exact h.grow.cole b e he
  · intro a p q b nd hb hp hq
    simp only [env,sofTestS,h.localSure (cl b hb),hinted_agree p (fun a ha => cod a (hp a ha)),
      hinted_agree q (fun a ha => cod a (hq a ha))]
  · intro m d hm
    exact congrArg (fun o : Option Bool => o.getD false) (dr.cod m d hm)

theorem prepare {p q : Nomm} {who : Bell} (cp : ∀ a ∈ callB p, ∃ m, realOf L.code a = some m)
    (cq : ∀ a ∈ callB q, ∃ m, realOf L.code a = some m)
    (hw : ∃ m, realOf L.code who = some m) (v key a) :
    prepareArgs L' j' p q v who key a = prepareArgs L j p q v who key a := by
  have ph := hinted_agree p (cod := (codeTabOf L.code).pure) (cod' := (codeTabOf L'.code).pure) (h.agree cp).cod
  have qh := hinted_agree q (cod := (codeTabOf L.code).pure) (cod' := (codeTabOf L'.code).pure) (h.agree cq).cod
  simp only [prepareArgs,bakedFor,shapeFor,h.model hw,h.localSure hw,ph,qh]

theorem run_eq (mode k) (v : Lay) (n : Nomm)
    (cl : ∀ a ∈ callB n, ∃ m, realOf L.code a = some m) :
    run L' j' mode k v n = run L j mode k v n := by
  induction k generalizing v n with
  | zero => rfl
  | succ k ih =>
    have eq := h.agree cl
    have next := step_agree (R := run L j mode k v) (R' := run L' j' mode k v)
      eq (fun m hm => ih v m (fun a ha => cl a (hm a ha))) n (fun _ h => h)
    funext goal region
    cases n <;> try exact congrFun (congrFun next goal) region
    case n7 p q =>
      have hp := ih v p (fun a ha => cl a (by simp [callB,ha]))
      have hq := fun lay => ih lay q (fun a ha => cl a (by simp [callB,ha]))
      simp only [run,step,hp,hq]
    case mean p b q body key =>
      have nn := step_agree (R := run L j mode k v) (R' := run L' j' mode k v)
        eq (fun m hm => ih v m (fun a ha => cl a (hm a ha))) (.n11d Tag.mean p q body)
          (fun a ha => List.mem_cons_of_mem _ ha)
      simp only [run,step,eq.konst b (by simp [callB]),next,nn]
    case n2 p q info =>
      rcases info with _|⟨b,key,a⟩
      · exact congrFun (congrFun next goal) region
      have hb : b ∈ callB (.n2 p q (some (b,key,a))) := by simp [callB]
      have cp : ∀ a ∈ callB p, ∃ m, realOf L.code a = some m :=
        fun x hx => cl x (by simp [callB,hx])
      have cq : ∀ a ∈ callB q, ∃ m, realOf L.code a = some m :=
        fun x hx => cl x (by simp [callB,hx])
      have he : Treap.get j'.cole b = Treap.get j.cole b := eq.ring b hb
      have ph := pastL_agree (S := LS) (Map := TM) p (hinted_agree p (cod := (codeTabOf L.code).pure)
        (cod' := (codeTabOf L'.code).pure) (h.agree cp).cod)
      simp only [run,step,eq.pure b hb,next,h.prepare cp cq (cl b hb),Link.Entries.Run.invoke,
        ih v p cp,ih v q cq,he,ph]

end Extension
end
end Formalization.Link.Entries.Run
