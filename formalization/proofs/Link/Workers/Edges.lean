import proofs.Link.Workers.Compiled
import proofs.Link.Analysis.AnaBakeTouch
import proofs.Link.Library.Higher
import proofs.Link.Library.Lists
import proofs.Sound.Workers.Edges

/-! Link the pill's worker-edges arm, first at a pole, then at a
block and finally on all values of the block treap in tap order. -/
namespace Formalization.Link.Workers
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Frame SkaModel.Ana SkaModel.Glue
open SkaModel.Raw.RawStGenCheck SkaModel.Worker Compiler.AnaR

attribute [local irreducible] layer2 optimizeContext

private def blockBunt : Noun :=
  (C (A 0) (C (A 0) (C (A 7171938) (A 0))))

private def poleBunt : Noun :=
  (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))

private def poleBody : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7168355)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102819)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6647144)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 6709603)) (C (A 0) (A 12)))))))))))))))) (C (C (C (A 1) (A 0)) (C (A 0) (A 26))) (C (A 1) (A 0)))))

private def blockBody : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) poleBunt) (C (C (A 1) poleBody) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 6712682)) (C (A 0) (A 118)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7368042)) (C (A 0) (A 118))))))) (C (C (C (A 0) (A 238)) (C (A 0) (A 2))) (C (A 0) (A 2)))))))

private def edgesBody : Noun :=
  (C (A 8) (C (C (A 9) (C (A 1564410) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 524287)))) (C (A 9) (C (A 702) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) blockBunt) (C (C (A 1) blockBody) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2))))))))


theorem edges_body : edgesFol = edgesBody := by
  unfold edgesFol plainBody edgesArm optimizeContext
  kernel_rfl

set_option maxHeartbeats 800000 in
private theorem pole_link (ctx : Noun) (p : Pole) :
    nock (C poleBody (C p.toNoun ctx)) poleBody = some (unitNoun Bell.toNoun (poleEdge p)) := by
  cases p <;> simp [poleBody, Pole.toNoun, poleEdge, unitNoun, nock_exec, Tag.cal, Tag.caf, Tag.cam,
    Tag.cel, Tag.con, Tag.csf, Tag.csl, Tag.csm, Tag.equ, Tag.hce, Tag.hcp, Tag.hde, Tag.hdp, Tag.hed,
    Tag.hse, Tag.hsp, Tag.imm, Tag.inc, Tag.lob, Tag.mov, Tag.nok, Tag.spy, Tag.tal, Tag.hmp, Tag.hme] <;>
    rfl

private theorem murn_arm (c : Noun) :
    nock c murn.arm = some (C murn.battery (C (C (A 0) buntGate) c)) := by
  nock_open murn.arm; simp only [nock_exec]; rfl

private theorem block_link (ctx : Noun) (x : Blob) :
    nock (C blockBody (C x.toNoun (C edgesBody (C ctx optimizeContext)))) blockBody =
      some (listNoun Bell.toNoun (edges x)) := by
  have hm := nock_of_minkR (murn_link libP Pole.toNoun Bell.toNoun poleEdge
    (L := x.body) (bs := poleBunt) (bc := C blockBody (C x.toNoun (C edgesBody (C ctx optimizeContext))))
    rfl (fun p _ gul tr => minkR_of_nock libP gul tr (pole_link _ p)) (A 0) [])
  rw [show x.toNoun = _ from Blob.toNoun.eq_1 x] at hm ⊢
  simp only [blockBody, nock_exec, optimizeContext_layer2,murn.arm_at,murn_arm] at hm ⊢
  rw [hm]
  clear hm
  cases x with
  | mk par ops f =>
    cases f <;> simp [nock_exec,edges,termEdge,Termin.toNoun,Tag.clq,Tag.eqq,Tag.brn,
      Tag.lti,Tag.brz,Tag.hop,Tag.jmp,Tag.jmf,Tag.jsp,Tag.jsf,Tag.don,Tag.bom] <;> rfl

noncomputable def destinations (s : Straight TM) : List Bell :=
  ((TreapMap.tap s.blocks).map fun x => edges x.2).flatten

theorem edges_run (s : Straight TM) :
    returns edgesFol s.toNoun optimizeContext (listNoun Bell.toNoun (destinations s)) := by
  have hv := val_by layer2 (TreapMap.toNoun Blob.toNoun s.blocks) (s.blocks.2 Blob.toNoun)
  erw [valList_eq_tapList (mug := mugF) (s.blocks.2 Blob.toNoun), TreapMap.tapList_toNoun, List.map_map] at hv
  have ht := nock_of_minkR (turn_link libP (fun x : Nat × Blob => x.2.toNoun)
    (fun x => listNoun Bell.toNoun (edges x.2)) (TreapMap.tap s.blocks) blockBody blockBunt
    (C edgesBody (C s.toNoun optimizeContext)) (A 0) [] (fun x _ => block_link s.toNoun x.2))
  have hz := nock_of_minkR (zing_link libP Bell.toNoun
    ((TreapMap.tap s.blocks).map fun x => edges x.2) (A 0) [])
  rw [listNoun_listN, List.map_map] at hz
  rw [listNoun_listN, listNoun_listN] at ht
  unfold returns destinations
  rw [edges_body]
  simp only [edgesBody,Straight.toNoun,nock_exec,optimizeContext_layer2,zing.arm_at,
    zing_arm',turn.arm_at,turn_arm, «by».arm_at,by_arm,by_val_at] at ht ⊢
  erw [hv]
  simp only [nock_exec]
  erw [ht]
  simp only [nock_exec]
  exact hz

theorem destinations_spec (s : Straight TM) (topo : List Nat) (b : Bell) :
    b ∈ destinations s ↔ (Raw.mk (Map := TM) s.blocks topo s.nargs).Calls b := by
  simp only [destinations, List.mem_flatten,List.mem_map]
  constructor
  · rintro ⟨_,⟨⟨i,x⟩,hg,rfl⟩,he⟩
    exact ⟨i,x,(TreapMap.mem_tap _ _ _).mp hg,he⟩
  · rintro ⟨i,x,hg,he⟩
    exact ⟨edges x,⟨(i,x),(TreapMap.mem_tap _ _ _).mpr hg,rfl⟩,he⟩

end Formalization.Link.Workers
