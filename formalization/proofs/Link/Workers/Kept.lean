import proofs.Link.Workers.Actuals

namespace Formalization.Link.Workers.Trim
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Worker
open SkaModel.Raw.RawStGenCheck Gen.TrimWorker
attribute [local irreducible] optimizeContext layer2
noncomputable section

def keptArm := (slot? armtab.«s5/kept-by».cax optimizeContext).getD (A 0)
def keptFol := plainBody keptArm

theorem kept_at : slot? armtab.«s5/kept-by».cax optimizeContext = some keptArm := by
  unfold keptArm optimizeContext
  kernel_rfl

theorem kept_gate : nock optimizeContext keptArm =
    some (C keptFol (C (plainBunt keptArm) optimizeContext)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt keptArm optimizeContext
  kernel_rfl

theorem kept_formula : keptFol = store.env «s5/kept-by/$».row.f := by
  unfold keptFol keptArm plainBody optimizeContext
  kernel_rfl

set_option maxRecDepth 100000 in
theorem kept_context : fits store kept_by_context optimizeContext := by
  unfold optimizeContext; prove_fits

theorem kept_link (used : SetN) (xs : List (Option Nat)) (ps : List Nat) {ys}
    (h : keptBy (mask used) xs ps = some ys) :
    nock (C keptFol (C (C (listNoun (unitNoun A) xs) (C (listNoun A ps) (FinMap.setNoun used)))
      optimizeContext)) keptFol = some (listNoun (unitNoun A) ys) := by
  rw [kept_formula,kept_by_formula]
  exact nock_of_minkR («s5/kept-by».link libP kept_context xs ps used optimizeContext_layer2 _ h (A 0) [])

def actGate (s l m : Noun) :=
  C actBody (C (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0)) (context s l m))

def walkFrame (s l m ks seen out : Noun) :=
  C walkBody (C out (C seen (C ks (C (actGate s l m) (context s l m)))))

def edgeFrame (s l m ks seen out b : Noun) := C b (walkFrame s l m ks seen out)

theorem edge_link (s : Straight TM) (l m ks out b : Noun) (used : SetN)
    {seen : List Nat} (hu : mask used = observed seen) {j j' : Jmp}
    (h : edge s.blocks seen j = some j') :
    nock (C edgeBody (C j.toNoun (edgeFrame s.toNoun l m ks (FinMap.setNoun used) out b)))
      edgeBody = some j'.toNoun := by
  simp only [edge,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  obtain ⟨x,hx,ys,hy,rfl⟩ := h
  have hg := nock_of_minkR (gotBy_link libP Blob.toNoun s.blocks j.there x (A 0) [] hx)
  rw [← hu] at hy
  have hk := kept_link used _ _ hy
  simp [edgeBody,edgeFrame,walkFrame,context,nock_exec,Straight.toNoun,Jmp.toNoun,
    optimizeContext_layer2,«by».arm_at,«by».got.arm_at,hg,Blob.toNoun,kept_at,kept_gate,hk]

def finFrame (s l m ks seen out b : Noun) :=
  let tail := edgeFrame s l m ks seen out b
  C (C edgeBody (C (C (A 0) (A 0)) tail)) tail

set_option maxHeartbeats 1200000 in
theorem fin_link (s : Straight TM) (l : Live) (m ks out : Noun) (used : SetN)
    {seen : List Nat} (hu : mask used = observed seen) (ps ops : Noun) {f f' : Termin}
    (nl : ∀ i r z o, f ≠ .lti i r z o)
    (h : finish (masks l) s.blocks seen f = some f') :
    nock (finFrame s.toNoun (FinMap.toNoun FinMap.setNoun l) m ks (FinMap.setNoun used) out
      (C ps (C ops f.toNoun))) finExpr = some f'.toNoun := by
  have he := fun (j j' : Jmp) (e : edge s.blocks seen j = some j') =>
    edge_link s (FinMap.toNoun FinMap.setNoun l) m ks out (C ps (C ops f.toNoun)) used hu e
  simp only [edgeFrame,walkFrame,actGate] at he
  cases f <;> simp [finish,bind,Option.bind_eq_some_iff] at h
  all_goals first
    | subst f'
    | obtain ⟨j,hj,rfl⟩ := h; have hj' := he _ _ hj
    | obtain ⟨z,hz,o,ho,rfl⟩ := h; have hz' := he _ _ hz; have ho' := he _ _ ho
  all_goals first
    | exact False.elim (nl _ _ _ _ rfl)
    | simp_all [finFrame,edgeFrame,walkFrame,actGate,finExpr,nock_exec,
        Termin.toNoun,Tag.clq,Tag.eqq,Tag.brn,Tag.brz,Tag.hop,Tag.jmp,Tag.jmf,
        Tag.jsp,Tag.jsf,Tag.don,Tag.bom,act_link] <;> rfl

end
end Formalization.Link.Workers.Trim
