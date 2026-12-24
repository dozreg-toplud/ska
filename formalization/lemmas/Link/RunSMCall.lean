import lemmas.Link.GrowSfM
import lemmas.Total.DrvFinal
import lemmas.Link.CacheForm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The direct call of `%2` at `mono` `&`: the model its case entries are stated on (track RUM, run two)

A file of its own, so that the generic cases (which import `GrowSfM.lean`) do not rebuild when it changes.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

variable {ε κ : Type}
/-! ## The direct call of `%2` at `mono` `&`, for its case entries (track RUM, run two)

The Hoon of the direct call (3982 to 4106) reads the callee's need from the cache (`+callee-need`: the leaf `hcn` of
the trap, a read of the environment) unless the memo key is a cell.  The case entries are stated on `callDMSk`, the
text of `callDMS` (`lemmas/Link/RunSM.lean`) below that read, under the read written as `readM`, the form the leaf
speaks of; `callDMS_read` / `callDMS_this` say that this is `callDMS` where the test "pure callee, product not used"
says no, and `Grow.stepSMn2` / `Grow.stepSMn2c` turn a case's conclusion into the trap's. -/

/-- **The direct call at `mono` `&` below the read of the callee's need** (Hoon 4011 to 4106 at `mono` `&`). -/
def callDMSk (env : CallEnv) (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (b : Bell) (key : Option Noun) (goal : CGoalL LS) (region : List Nat) (bNed : NeedOrd) : CMS TM (NextL LS) := do
  let subNed ← Comp.liftS (needOrdAllocRegs bNed)
  let (subPes, callBlock) ← monoBlocksRS b (env.ring b) key subNed goal
  let nexArg0 : NextL LS := ⟨Lazy.ofSure (lazyReg subPes), jmp0 callBlock⟩
  let nexArg ← withSoft fun sf => if sf callBlock then softBond nexArg0 region else pure nexArg0
  let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
    else rq (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS TM (NextL LS))
  let nexFol ← Comp.liftS (pastL env.cod nexFol p region)
  let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
  copyLS nexSub nexFol.laz

/-- **The test "pure callee, product not used" (Hoon 3990) says no.** -/
def NoDrop (pu : Bool) (goal : CGoalL LS) : Prop :=
  ∀ laz th, goal = CGoalL.next laz th → (pu && Lazy.noneEquivalentL laz) = false

theorem callDMS_match (env : CallEnv) (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (b : Bell) (key : Option Noun) (goal : CGoalL LS) (region : List Nat) (hd : NoDrop (env.pure b) goal) :
    callDMS env rp rq p q b key goal region =
      match memoNeed key (env.need b) with
      | some bNed => callDMSk env rp rq p q b key goal region bNed
      | Option.none => fun _ => Option.none := by
  unfold callDMS
  cases goal with
  | next laz th => simp only [hd laz th rfl]; rfl
  | pick z o => rfl
  | done => rfl

/-- **The direct call where the memo key is no cell**: the read of the callee's need, then `callDMSk`. -/
theorem callDMS_read (env : ε → CallEnv) (e : ε) (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (b : Bell) (key : Option Noun) (goal : CGoalL LS) (region : List Nat) (hd : NoDrop ((env e).pure b) goal)
    (hkey : ∀ x y, key ≠ some (Noun.cell x y)) :
    callDMS (env e) rp rq p q b key goal region =
      (readM (fun e => (env e).need b) e >>= fun bNed => callDMSk (env e) rp rq p q b key goal region bNed) := by
  have hm : memoNeed key ((env e).need b) = (env e).need b := by
    unfold memoNeed
    split
    · exact absurd rfl (hkey _ _)
    · rfl
  rw [callDMS_match (env e) rp rq p q b key goal region hd, hm]
  funext s
  cases hn : (env e).need b with
  | none => simp [readM, bind, StateT.bind, hn]
  | some nd => simp [readM, bind, StateT.bind, hn]

/-- **The direct call at a cell memo key** (persistent memoization: the need is `this`, nothing is read). -/
theorem callDMS_this (env : CallEnv) (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (b : Bell) (x y : Noun) (goal : CGoalL LS) (region : List Nat) (hd : NoDrop (env.pure b) goal) :
    callDMS env rp rq p q b (some (Noun.cell x y)) goal region =
      callDMSk env rp rq p q b (some (Noun.cell x y)) goal region NeedOrd.this := by
  rw [callDMS_match env rp rq p q b _ goal region hd]
  rfl

/-- **The conclusion of a case of the direct call, at mono `&`** (memo key no cell). -/
theorem Grow.stepSMn2 {env : ε → CallEnv} {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell}
    {key : Option Noun} {goal : CGoalL LS} {region : List Nat} {g : GenSf TM} {t : ε} {B : ε → Prop}
    {r : NextL LS × GenSf TM} (hkey : ∀ x y, key ≠ some (Noun.cell x y))
    (ht : NoDrop ((env t).pure b) goal) (hB : ∀ e2, B e2 → NoDrop ((env e2).pure b) goal)
    (h : Grow (fun e => readM (fun e => (env e).need b) e >>= fun bNed =>
      callDMSk (env e) (runSM (env e) snd sup p) (runSM (env e) snd sup q) p q b key goal region bNed) g t B r) :
    Grow (fun e => runSM (env e) snd sup (Nomm.n2 p q (some (b, key))) goal region) g t B r :=
  ⟨(congrFun ((runSM_n2d sup p q b key goal region).trans
      (callDMS_read env t _ _ p q b key goal region ht hkey)) g).trans h.1,
   fun e2 h2 => (congrFun ((runSM_n2d sup p q b key goal region).trans
      (callDMS_read env e2 _ _ p q b key goal region (hB e2 h2) hkey)) g).trans (h.2 e2 h2)⟩

/-- **The conclusion of a case of the direct call at a cell memo key, at mono `&`.** -/
theorem Grow.stepSMn2c {env : ε → CallEnv} {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {p q : Nomm} {b : Bell}
    {x y : Noun} {goal : CGoalL LS} {region : List Nat} {g : GenSf TM} {t : ε} {B : ε → Prop}
    {r : NextL LS × GenSf TM}
    (ht : NoDrop ((env t).pure b) goal) (hB : ∀ e2, B e2 → NoDrop ((env e2).pure b) goal)
    (h : Grow (fun e => callDMSk (env e) (runSM (env e) snd sup p) (runSM (env e) snd sup q) p q b
      (some (Noun.cell x y)) goal region NeedOrd.this) g t B r) :
    Grow (fun e => runSM (env e) snd sup (Nomm.n2 p q (some (b, Noun.cell x y))) goal region) g t B r :=
  ⟨(congrFun ((runSM_n2d sup p q b _ goal region).trans
      (callDMS_this (env t) _ _ p q b x y goal region ht)) g).trans h.1,
   fun e2 h2 => (congrFun ((runSM_n2d sup p q b _ goal region).trans
      (callDMS_this (env e2) _ _ p q b x y goal region (hB e2 h2))) g).trans (h.2 e2 h2)⟩

/-- **(HINTED) from the direct callees**: the text of `hinted_of` (`lemmas/Total/DrvFinal.lean`) over `infoB` (a
`%mean` reads no flag of its bell). -/
theorem hinted_of_infoB {cod : Bell → Option Bool} : ∀ nm : Nomm, (∀ k, k ∈ infoB nm → ∃ pu, cod k = some pu) →
    Hinted cod nm := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h
    have hp := ihp (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
    exact ⟨orB_some hp.some hq.some, hp, hq⟩
  | n0 a => intro _; trivial
  | n1 x => intro _; trivial
  | n2 p q info ihp ihq =>
    intro h
    cases info with
    | none =>
      have hp := ihp (fun k hk => h k (List.mem_append_left _ hk))
      have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
      exact ⟨⟨true, rfl⟩, hp, hq⟩
    | some bk =>
      obtain ⟨b, key⟩ := bk
      have hp := ihp (fun k hk => h k (List.mem_cons_of_mem _ (List.mem_append_left _ hk)))
      have hq := ihq (fun k hk => h k (List.mem_cons_of_mem _ (List.mem_append_right _ hk)))
      obtain ⟨pu, epu⟩ := h b List.mem_cons_self
      exact ⟨orB_some ⟨!pu, by rw [epu]; rfl⟩ (orB_some hp.some hq.some), hp, hq⟩
  | n3 p ih => intro h; exact ih h
  | n4 p ih => intro h; exact ih h
  | n5 p q ihp ihq =>
    intro h
    have hp := ihp (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
    exact ⟨orB_some hp.some hq.some, hp, hq⟩
  | n6 p q r ihp ihq ihr =>
    intro h
    have hp := ihp (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ (List.mem_append_left _ hk)))
    have hr := ihr (fun k hk => h k (List.mem_append_right _ (List.mem_append_right _ hk)))
    exact ⟨orB_some hp.some (orB_some hq.some hr.some), hp, hq, hr⟩
  | n7 p q ihp ihq =>
    intro h
    have hp := ihp (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
    exact ⟨orB_some hp.some hq.some, hp, hq⟩
  | n10 a v q ihv ihq =>
    intro h
    have hv := ihv (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
    exact ⟨orB_some hv.some hq.some, hv, hq⟩
  | n11s tag q body ih =>
    intro h
    have hq := ih h
    exact ⟨orB_some ⟨_, rfl⟩ hq.some, hq⟩
  | n11d tag hh q body ihh ihq =>
    intro h
    have h1 := ihh (fun k hk => h k (List.mem_append_left _ hk))
    have hq := ihq (fun k hk => h k (List.mem_append_right _ hk))
    exact ⟨orB_some ⟨_, rfl⟩ (orB_some h1.some hq.some), h1, hq⟩
  | n12 p q ihp ihq =>
    intro h
    exact ⟨ihp (fun k hk => h k (List.mem_append_left _ hk)), ihq (fun k hk => h k (List.mem_append_right _ hk))⟩
  | mean p b q body k ihp ihq =>
    intro h
    exact ⟨ihp (fun k hk => h k (List.mem_append_left _ hk)),
      ihq (fun k hk => h k (List.mem_append_right _ hk))⟩

/-- **`+hinted` returns where every direct callee has code** (`got:by` of the code table does not crash): what
(SOUND-COD) to any depth past zero gives. -/
theorem hinted_of_sndD {cod : Bell → Option Nomm} {pu : Bell → Option Bool} {d : Nat} {nm : Nomm}
    (hc : ∀ b m, cod b = some m → ∃ v, pu b = some v) (h : SndD cod (d + 1) nm) : ∃ r, hinted pu nm = some r :=
  (hinted_of_infoB nm (fun b hb => by
    obtain ⟨m, hm, -⟩ := h.2 b hb
    exact hc b m hm)).some

end Formalization.Link

#print axioms Formalization.Link.callDMS_read
#print axioms Formalization.Link.callDMS_this
#print axioms Formalization.Link.Grow.stepSMn2
#print axioms Formalization.Link.Grow.stepSMn2c
#print axioms Formalization.Link.hinted_of_sndD
