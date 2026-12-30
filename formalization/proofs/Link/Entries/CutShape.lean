import proofs.Sound.Nary.Guard
import proofs.Link.Entries.Input
import proofs.Link.Entries.Cut
import proofs.Link.Poke.OptimizeLink

namespace Formalization.Link.Entries
open Nock SkaModel SkaModel.Comp SkaModel.Nary Compiler SkaModel.Total
open SkaModel.Ana SkaModel.Raw.RawStGenCheck

/-- The gate's cursor assertion and map lookups for input registers.
No inhabitant of the input shape is needed to justify compilation. -/
theorem cut_total {n : NeedOrd} (ht : Tree n) {width : Nat}
    (hw : countArgs n = some width) (used : FinMap Nat Unit) :
    ∃ c, cutInput (mask used) n 0 = some c ∧ Tree c.need ∧
      nock (C cutFol (C (cutSample n used) Gate.optimizeContext)) cutFol =
        some (cutResult c.need width c.keys.length (number c.keys 0 HoonMap.empty)) ∧
      ∀ i, i < width → mask used i = true →
        ∃ j, HoonMap.get (number c.keys 0 (HoonMap.empty : Ren)) i = some j ∧ j < c.keys.length := by
  obtain ⟨c,w,hc,ht',hw',he⟩ := ht.cut (mask used) 0
  rw [Nat.zero_add, Option.some.inj (hw'.symm.trans hw)] at he
  refine ⟨c,hc,ht',by simpa [he] using cut_run used hc,?_⟩
  intro i hi hm
  obtain ⟨_,hd,hk⟩ := cut_keys _ hc
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ((hk i).mpr ⟨Nat.zero_le _,he.symm ▸ hi,hm⟩)
  exact ⟨j,by simpa using number_index hd hj 0 (HoonMap.empty : Ren),by simpa using (show c.keys[j]?.isSome = true by rw [hj]; rfl)⟩

/-- From the local analysis to the actual cut gate. The two conditions
on the body are what the compiler must establish for the optimized SSA
it hands to the backward walk. -/
theorem shape_cut (who : Bell) {n : Nomm} (ha : Axis10 n) (k : Sock) :
    ∃ t b, inputShape who n = some t ∧ returns Input.shapeN (C n.toNoun who.toNoun) Input.ctx t.toNoun ∧
      bakeNeedOrd t k = some b ∧
      ∀ (s : Straight TM), s.need = b → OptOK s →
        ∃ out topo, Optimized s out topo ∧
          ∀ used : FinMap Nat Unit, ∃ c, cutInput (mask used) out.need 0 = some c ∧
            nock (C cutFol (C (cutSample out.need used) Gate.optimizeContext)) cutFol =
              some (cutResult c.need out.nargs c.keys.length (number c.keys 0 HoonMap.empty)) ∧
            (∀ sub vs, SkaModel.split (guardInput (mask used) out.need 0) sub = some vs ↔
              ∃ args, SkaModel.split out.need sub = some args ∧ select (mask used) 0 args = vs) ∧
            ∀ sub args, SkaModel.split out.need sub = some args →
              SkaModel.split c.need sub = some (select (mask used) 0 args) := by
  obtain ⟨t,hp,ht⟩ := shape_total who ha
  obtain ⟨b,hb,ht'⟩ := ht.tree.baked k
  refine ⟨t,b,hp,Input.shape_link hp,hb,?_⟩
  intro s he ho
  obtain ⟨out,topo,h⟩ := optimized ho
  refine ⟨out,topo,h,?_⟩
  intro used
  have hn : Tree out.need := by rw [h.input.1,he]; exact ht'
  have hw : countArgs out.need = some out.nargs := by rw [h.input.1,h.input.2]; exact ho.count
  obtain ⟨c,hc,_,hg,_⟩ := cut_total hn hw used
  exact ⟨c,hc,hg,fun _ _ => guard_iff _ hn,fun _ _ hs => (cut_split _ hc hs).2.2⟩

end Formalization.Link.Entries
