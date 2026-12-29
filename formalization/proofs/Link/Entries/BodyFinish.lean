import proofs.Link.Entries.BodyArms
import proofs.Link.Compile.SoftDoneText
import proofs.generated.Link.WalkKern.SecondFact
import proofs.generated.Link.NeedFits.SecondFact
import proofs.generated.Link.ToStraight.SecondFact

namespace Formalization.Link.Entries.Body
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open SkaModel.Nary Coerce
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

variable (ls b c : Noun) {g : GenSf TM}

theorem bake_link {n d : Need} {k : Sock} {imm : List (Nat × Noun)}
    (h : bakeNeed n k = some (d,imm)) :
    returns bakeFol (C (needNoun n) k.toNoun) compileSccContext (C (needNoun d) (immN imm)) := by
  have he : bakeFol = Gen.NeedFits.formula5 := by
    unfold bakeFol fastBody bakeArm compileSccContext
    kernel_rfl
  have hf : fits Gen.NeedFits.store Gen.NeedFits.bake_need_context compileSccContext := by
    unfold compileSccContext
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.NeedFits.«s6/bake-need».link libP hf n k _ h (A 0) [])

theorem alloc_link {t : NeedOrd} {n : Need} {G : Comp.Gen TM} (hd : g.g.drop = false)
    (h : needOrdAllocRegs t g.g = some (n,G)) :
    returns allocFol t.toNoun (door g c ls b) (C (needNoun n) (state {g with g := G} c)) := by
  have he : allocFol = Gen.SoftEmit.formula9 := by
    unfold allocFol fastBody allocArm battery
    kernel_rfl
  have hf : fits Gen.SoftEmit.store Gen.SoftEmit.need_ord_alloc_regs_context (door g c ls b) := by
    unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
    rw [hd]
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.SoftEmit.«s6/comp/$/need-ord-alloc-regs».link libP (bat := battery)
    (pay := pay ls b) (fr := softFrame g.soft g.sofp c (A 0)) g.g hf t hd _ h (A 0) [])

theorem kerf_link {n : NextL LS} {o r : Nat} {g' : GenSf TM} (hd : g.g.drop = false)
    (h : kerfS n g = some ((o,r),g')) :
    returns kerfFol (nextNoun n) (door g c ls b) (C (C (A o) (A r)) (state g' c)) := by
  have he : kerfFol = Gen.WalkKern.formula37 := by
    unfold kerfFol fastBody kerfArm battery
    kernel_rfl
  have hf : fits Gen.WalkKern.store Gen.WalkKern.kerf_context (door g c ls b) := by
    unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
    rw [hd]
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.WalkKern.«s6/comp/$/kerf».link libP (bat := battery)
    (cache := c) (sofs := A 0) g hf n hd (layer₂ ls b) (layer₁ ls b) _ h (A 0) [])

theorem done_link {G : Comp.Gen TM} (hd : g.g.drop = false)
    (h : softDone softEmit TreapMap.tap g = some G) :
    nock (door g c ls b) doneArm = some (state {g with g := G} c) := by
  have he : doneArm = Gen.SoftDone.formula1 := by unfold doneArm battery; kernel_rfl
  have hf : fits Gen.SoftDone.store Gen.SoftDone.soft_done_arm_context (door g c ls b) := by
    unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
    rw [hd]
    prove_fits
  have hg : ∀ (g' : Comp.Gen TM), g'.drop = false →
      fits Gen.SoftEmit.store Gen.SoftEmit.soft_emit_context (C battery (C (genNoun g' (softFrame g.soft g.sofp c (A 0))) (pay ls b))) := by
    intro g' he
    unfold battery pay gate softFrame genNoun compileSccContext
    rw [he]
    prove_fits
  rw [he]
  exact nock_of_minkR (softDone_text libP (bat := battery) (pay := pay ls b)
    (cN := c) (sofs := A 0) g hf hg hd (layer₂ ls b) (layer₁ ls b) _ h (A 0) [])

theorem straight_link {n : Need} {o : Nat} {y : Straight TM} (hd : g.g.drop = false)
    (h : toStraightF g.g.cond g.g.blocks n o = some y) :
    returns toStraightFol (entry n o) (door g c ls b) y.toNoun := by
  have he : toStraightFol = Gen.ToStraight.formula36 := by
    unfold toStraightFol fastBody toStraightArm battery
    kernel_rfl
  have hf : fits Gen.ToStraight.store Gen.ToStraight.to_straight_context (door g c ls b) := by
    unfold door battery state pay gate genSfNoun softFrame genNoun compileSccContext
    rw [hd]
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.ToStraight.«s6/comp/$/to-straight».link libP hf battery (pay ls b)
    (softFrame g.soft g.sofp c (A 0)) g.g (n,o) rfl (layer₂ ls b) (layer₁ ls b) _ h (A 0) [])

theorem lazy_drop {n : Need} {cape : Cape} {o : Nat} {l : Lazy LS} {g' : GenSf TM}
    (h : naryLazyS n cape o l g = some ((),g')) : g'.g.drop = g.g.drop := by
  rw [naryLazyS_eq,Option.bind_eq_some_iff] at h
  obtain ⟨p,hp,hh⟩ := h
  have he := narySureS_drop (fun _ => inferInstance) hp
  generalize l.ents = es at hh
  clear hp
  induction es generalizing p with
  | nil => simp only [List.foldlM_nil,Option.pure_def,Option.some.injEq] at hh; subst p; exact he
  | cons e es ih =>
    rw [List.foldlM_cons] at hh
    obtain ⟨q,hq,ht⟩ := Option.bind_eq_some_iff.mp hh
    exact ih q ((narySureS_drop (fun _ => inferInstance) hq).trans he) ht

/-- Finalization after the shared run. The cache returned by +run is
passed through unchanged by either sequence of code generation steps. -/
inductive Final (func : Bell) (shape : NeedOrd) (s : GenSf TM) :
    Bool → NextL LS → Straight TM → Prop where
  | mono {nex o r u G out}
      (hk : kerfS nex s = some ((o,r),u))
      (hs : softDone softEmit TreapMap.tap u = some G)
      (ht : toStraightF G.cond G.blocks (.this r) o = some out) :
      Final func shape s true nex out
  | nary {cape dat laz o nd G d imm u H F out}
      (hb : func.less = .mk cape dat)
      (ha : needOrdAllocRegs shape s.g = some (nd,G))
      (hbake : bakeNeed nd func.less = some (d,imm))
      (hl : naryLazyS nd cape o laz {s with g := G} = some ((),u))
      (hs : softDone softEmit TreapMap.tap u = some H)
      (hop : addOps o (loads imm) H = some ((),F))
      (ht : toStraightF F.cond F.blocks d o = some out) :
      Final func shape s false ⟨laz,jmp0 o⟩ out

theorem Final.link {func : Bell} {shape : NeedOrd} {m : Bool} {nex : NextL LS} {y : Straight TM}
    (ca n : Noun) (hd : g.g.drop = false) (h : Final func shape g m nex y) :
    nock (finishFrame ls func.toNoun ca n m shape (nextNoun nex) (state g c)) finishBody =
      some (C y.toNoun c) := by
  cases h with
  | @mono nex o r u G out hk hs ht =>
    have hu := (drop_ofS hk).trans hd
    have hG := (RunSpec.softDone_keeps _ hs).2.trans hu
    exact Body.mono ls _ _ _ _ _ _ _ o r {u with g := G} _ _
      (kerf_link _ _ _ hd hk) (done_link _ _ _ hu hs)
      (straight_link (g := {u with g := G}) _ _ _ hG ht)
  | @nary cape dat laz o nd G d imm u H F out hb ha hbake hl hs hop ht =>
    have hG := (drop_of ha).trans hd
    have hu := (lazy_drop hl).trans hG
    have hH := (RunSpec.softDone_keeps _ hs).2.trans hu
    have hF := (drop_of hop).trans hH
    exact Body.nary ls ca n func cape dat hb shape laz o _ nd d imm c {g with g := G} u
      {u with g := H} F _ (alloc_link _ _ _ hd ha) (bake_link hbake) hG hl (done_link _ _ _ hu hs)
      hH hop (straight_link (g := {u with g := F}) _ _ _ hF ht)

theorem compile {func : Bell} {shape : NeedOrd} {m : Bool} {nex : NextL LS} {y : Straight TM}
    (c₁ c₂ out : Noun) (n : Nomm)
    (hi : returns inlFol (C func.toNoun (C ls (C (A 0) c))) compileSccContext (C n.toNoun c₁))
    (hp : returns shapeFol func.toNoun (door start c₁ ls func.toNoun) (C shape.toNoun (state start c₂)))
    (hr : returns runFol (runSample m n.toNoun shape) (door start c₂ ls func.toNoun)
      (C (nextNoun nex) (state g out)))
    (hd : g.g.drop = false) (h : Final func shape g m nex y) :
    returns compileFol (sam ls func.toNoun c m) compileSccContext (C y.toNoun out) := by
  apply compile_run
  exact (begin_run _ _ _ _ _ _ _ _ _ _ hi hp hr).trans (Final.link ls out c₁ n.toNoun hd h)

end
end Formalization.Link.Entries.Body
