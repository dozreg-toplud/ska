import proofs.Link.Workers.MapArms

/-! +map-regs calls a partial gate. Require it to return only at the
registers of the block being rewritten. -/
namespace Formalization.Link.Workers.Trim.Rename
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Worker SkaModel.Opt
open SkaModel.Raw.RawStGenCheck

attribute [local irreducible] layer2 rctx
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {rb rc : Noun} {f : Nat → Nat}

def AtRegs (rb rc : Noun) (f : Nat → Nat) (xs : List Nat) : Prop :=
  ∀ i ∈ xs, nock (C rb (C (A i) rc)) rb = some (A (f i))

theorem AtRegs.cons {i : Nat} {xs : List Nat} (h : AtRegs rb rc f (i::xs)) :
    nock (C rb (C (A i) rc)) rb = some (A (f i)) ∧ AtRegs rb rc f xs :=
  ⟨h i (by simp), fun k hk => h k (.tail _ hk)⟩

theorem AtRegs.append {xs ys : List Nat} (h : AtRegs rb rc f (xs ++ ys)) :
    AtRegs rb rc f xs ∧ AtRegs rb rc f ys :=
  ⟨fun k hk => h k (List.mem_append_left _ hk),fun k hk => h k (List.mem_append_right _ hk)⟩

theorem AtRegs.turn {xs : List Nat} (h : AtRegs rb rc f xs) (rs : Noun) :
    nock (C Pill.turn.battery (C (C (listNoun A xs) (C rb (C rs rc))) layer2)) Pill.turn.battery =
      some (listNoun A (xs.map f)) :=
  nock_of_minkR (turnT_link libP A A f rfl
    (fun i hi gul tr => minkR_of_nock libP gul tr (h i hi)) (A 0) [])

theorem AtRegs.options {xs : List (Option Nat)} (h : AtRegs rb rc f (xs.filterMap id)) (rs : Noun) :
    nock (C Pill.turn.battery (C (C (listNoun (unitNoun A) xs)
      (C liftBat (C (A 0) (C liftOuter (C (C rb (C rs rc)) layer2))))) layer2)) Pill.turn.battery =
      some (listNoun (unitNoun A) (xs.map (Option.map f))) := by
  refine nock_of_minkR (turnT_link libP (unitNoun A) (unitNoun A) (Option.map f) rfl ?_ (A 0) [])
  intro y hy gul tr
  apply liftGate_link libP A A f rfl
  intro i hi gul tr
  exact minkR_of_nock libP gul tr (h i (List.mem_filterMap.mpr ⟨y,hy,hi⟩))

noncomputable def mapCtx (rb rs rc : Noun) := C mapBody (C (C rb (C rs rc)) rctx)
noncomputable def bFrame (rb rs rc x : Noun) := C bBody (C x (mapCtx rb rs rc))
noncomputable def jGate (rb rs rc x : Noun) := C jBody (C (C (A 0) (A 0)) (bFrame rb rs rc x))
noncomputable def pFrame (rb rs rc x : Noun) := C (jGate rb rs rc x) (bFrame rb rs rc x)

theorem jump (rs x : Noun) (j : Jmp) (h : AtRegs rb rc f (jmpRegs j)) :
    nock (C jBody (C j.toNoun (bFrame rb rs rc x))) jBody = some (renJmp f j).toNoun := by
  simp [jBody,bFrame,mapCtx,nock_exec,rctx_l2,turn.arm_at,lift_at,lift_make,lift_slam,
    Jmp.toNoun,renJmp,h.options rs]

theorem pole (rs x : Noun) (p : Pole) (h : AtRegs rb rc f (poleRegs p)) :
    nock (C pBody (C p.toNoun (pFrame rb rs rc x))) pBody = some (renPole f p).toNoun := by
  cases p <;> simp only [poleRegs] at h
  all_goals
    repeat' first | obtain ⟨h₁,h⟩ := h.cons
    have hv := h.turn rs
    simp [pBody,pFrame,bFrame,mapCtx,nock_exec,rctx_l2,turn.arm_at,Pole.toNoun,renPole,
      Tag.imm,Tag.mov,Tag.con,Tag.hed,Tag.tal,Tag.inc,Tag.lob,Tag.cel,Tag.equ,
      Tag.hmp,Tag.hme,Tag.hcp,Tag.hce,Tag.hdp,Tag.hde,Tag.hsp,Tag.hse,
      Tag.cal,Tag.caf,Tag.cam,Tag.csl,Tag.csf,Tag.csm,Tag.spy,Tag.nok, *] <;> rfl

theorem fin (rs ps ops : Noun) (t : Termin) (nl : ∀ n s z o, t ≠ .lti n s z o)
    (h : AtRegs rb rc f (finRegs t)) :
    nock (pFrame rb rs rc (C ps (C ops t.toNoun))) finBody = some (renFin f t).toNoun := by
  have hj := fun j (hj : AtRegs rb rc f (jmpRegs j)) =>
    jump rs (C ps (C ops t.toNoun)) j hj
  cases t <;> simp only [finRegs] at h
  all_goals first | exact False.elim (nl _ _ _ _ rfl) | skip
  all_goals
    repeat' obtain ⟨h₁,h⟩ := h.cons
    first
    | obtain ⟨hz,ho⟩ := h.append
      have hz' := hj _ hz
      have ho' := hj _ ho
      simp only [bFrame,mapCtx,Termin.toNoun,Tag.clq,Tag.eqq,Tag.brn,Tag.brz] at hz' ho'
    | have hh := hj _ h
      simp only [bFrame,mapCtx,Termin.toNoun,Tag.hop] at hh
    | have hv := h.turn rs
    simp [finBody,pFrame,bFrame,jGate,mapCtx,nock_exec,rctx_l2,turn.arm_at,Termin.toNoun,renFin,
      Tag.clq,Tag.eqq,Tag.brn,Tag.brz,Tag.hop,Tag.jmp,Tag.jmf,Tag.jsp,Tag.jsf,Tag.don,Tag.bom, *] <;> rfl

theorem block (rs : Noun) (b : Blob) (nl : ∀ n s z o, b.fin ≠ .lti n s z o)
    (h : AtRegs rb rc f (regs b)) :
    nock (bFrame rb rs rc b.toNoun) bBody = some (renBlob f b).toNoun := by
  unfold regs at h
  obtain ⟨hp,h⟩ := h.append
  obtain ⟨hb,ht⟩ := h.append
  have hv := hp.turn rs
  have he := fin rs (listNoun A b.par) (listNoun Pole.toNoun b.body) b.fin nl ht
  have ho := nock_of_minkR (turnT_link libP Pole.toNoun Pole.toNoun (renPole f)
    (L := b.body) (bp := pBody) (bs := pBunt) (bc := pFrame rb rs rc b.toNoun)
    rfl (fun p hm gul tr => minkR_of_nock libP gul tr
      (pole rs b.toNoun p (fun i hi => hb i (List.mem_flatMap.mpr ⟨p,hm,hi⟩)))) (A 0) [])
  conv => lhs; arg 2; unfold bBody
  simp only [pFrame,jGate,bFrame,mapCtx,Blob.toNoun] at ho he ⊢
  simp [nock_exec,rctx_l2,turn.arm_at,hv,ho,he,renBlob]

theorem blocks (rs : Noun) (bl : TM Blob) (nl : NoLti bl)
    (h : ∀ k b, HoonMap.get bl k = some b → AtRegs rb rc f (regs b)) :
    nock (C «by».run.battery (C (C bBody (C bBunt (mapCtx rb rs rc)))
      (C «by».battery (C (blN bl) layer2)))) «by».run.battery =
        some (blN (mapVals (renBlob f) bl)) :=
  nock_of_minkR (runByV_link libP Blob.toNoun Blob.toNoun (renBlob f) rfl
    (fun k b hb gul tr => minkR_of_nock libP gul tr (block rs b (nl k b hb) (h k b hb))) (A 0) [])

end Formalization.Link.Workers.Trim.Rename
