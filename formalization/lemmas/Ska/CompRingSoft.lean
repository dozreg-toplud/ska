import lemmas.Ska.CompRingStraight
import lemmas.Ska.CompRingHint
import lemmas.Ska.SccLoopSoftTry

/-!
# The soft model through rings simulates the one with no ring (track R2)

The soft model (`runLCS2`, `finishLFCS2`, `SccLoopSoft*.lean`) holds the ring of a callee in two
places: the call block of `callLS` (`jumpOpR` / `callOpR` of `env.ring b`) and the entry of
`+soft-new` (`rin`), which `+soft-emit` reads for the ops of the pessimistic call.  So the run at
`env` and the run at `env.noRing` are related by the simulation of `CompRingSim.lean` on the
`Gen` part, and their `soft.gen` hold the same entries but for `rin`.

* `stripS`, `GenSfRel B rg`: two states of `CMS` with `Gen` parts related by `GenRel B`, the
  entries of the second those of the first with `rin` dropped, the `rin` of the first those of
  `rg`.  `SSim B rg`: `StSim` over it; `liftS_ssim`, `withSoft_ssim`, `softNew_ssim`,
  `softAsk_ssim`, `softBond_ssim`.
* The arms in `CMS`, by `cmsim`; **`runLCS2_ssim`**: one induction over the nomm.
* `+soft-emit` on an entry and on the entry with `rin` dropped (`softEmit_sim`; `+soft-free`
  reads only the erasure of the blocks, `softFreeF_erase`), `softDone_sim` (over a `tapS` that
  maps with the values, `TapMap`).
* **`ringsS`**: `RingsRel env.rings none` of `finishLFCS2 env` and `finishLFCS2 env.noRing`, at
  every end `pes` (track V3: `+coerce-soft`, `coerceSoftM_sim`, `finPes_rings`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]
variable {B : Blob → Blob → Prop} [BlobRel B] {rg : Bell → Option Noun}

/-! ## The relation of the states with `soft.gen` -/

/-- A soft entry with its ring dropped. -/
def stripS (c : SoftCall) : SoftCall := { c with rin := Option.none }

/-- **Two states of `+comp` with `soft.gen`**: the `Gen` parts related by `B`, the entries of the
second those of the first with the ring dropped, the rings of the first those of `rg`. -/
structure GenSfRel (B : Blob → Blob → Prop) (rg : Bell → Option Noun) (s s' : GenSf Map) : Prop where
  g : GenRel B s.g s'.g
  soft : ∀ k, HoonMap.get s'.soft k = (HoonMap.get s.soft k).map stripS
  rin : ∀ k c, HoonMap.get s.soft k = some c → c.kin = 2 ∨ c.rin = rg c.b

theorem GenSfRel.drop {s s' : GenSf Map} (h : GenSfRel B rg s s') : s.g.drop = s'.g.drop := h.g.drop

theorem GenSfRel.isSoft {s s' : GenSf Map} (h : GenSfRel B rg s s') : s.isSoft = s'.isSoft := by
  funext o
  simp only [GenSf.isSoft, h.soft o]
  cases HoonMap.get s.soft o <;> rfl

/-- **Two steps of `CMS` simulate each other** over `GenSfRel B rg`. -/
def SSim {α : Type} (B : Blob → Blob → Prop) (rg : Bell → Option Noun) (m m0 : CMS Map α) : Prop :=
  StSim (GenSfRel (Map := Map) B rg) m m0

/-- A step of `CM` lifted. -/
theorem liftS_ssim {α : Type} {m m0 : CM Map α} (h : CMSim B m m0) : SSim B rg (liftS m) (liftS m0) := by
  intro s s' hs
  have h1 := h s.g s'.g hs.g
  show StRes _ ((m s.g).map fun p => (p.1, (⟨p.2, s.soft⟩ : GenSf Map)))
    ((m0 s'.g).map fun p => (p.1, (⟨p.2, s'.soft⟩ : GenSf Map)))
  generalize m s.g = r at h1 ⊢
  generalize m0 s'.g = r0 at h1 ⊢
  rcases r with _ | ⟨a, g1⟩ <;> rcases r0 with _ | ⟨a0, g1'⟩
  · trivial
  · exact h1.elim
  · exact h1.elim
  · exact ⟨h1.1, h1.2, hs.soft, hs.rin⟩

theorem withSoft_ssim {α : Type} {k k0 : (Nat → Bool) → CMS Map α} (h : ∀ sf, SSim B rg (k sf) (k0 sf)) :
    SSim B rg (withSoft k) (withSoft k0) := by
  intro s s' hs
  show StRes _ (k s.isSoft s) (k0 s'.isSoft s')
  rw [← hs.isSoft]
  exact h _ s s' hs

theorem softNew_ssim (o kin : Nat) (b : Bell) (ned : Need) (sur : NeedOrd) (pro out : Nat) :
    SSim (Map := Map) B rg (softNew o kin b (rg b) ned sur pro out) (softNew o kin b Option.none ned sur pro out) := by
  intro s s' hs
  refine ⟨rfl, hs.g, fun k => ?_, fun k c hc => ?_⟩
  · simp only [HoonMap.get_put]
    split
    · rfl
    · exact hs.soft k
  · simp only [HoonMap.get_put] at hc
    split at hc
    · cases hc; exact Or.inr rfl
    · exact hs.rin k c hc

/-- `+soft-new` of a deferred `%mean` (kind 2: no ring on either side). -/
theorem softNew_mean_ssim (o : Nat) (b : Bell) (ned : Need) (sur : NeedOrd) (pro out : Nat) (aux : Option (Nat × Noun)) :
    SSim (Map := Map) B rg (softNew o 2 b Option.none ned sur pro out aux)
      (softNew o 2 b Option.none ned sur pro out aux) := by
  intro s s' hs
  refine ⟨rfl, hs.g, fun k => ?_, fun k c hc => ?_⟩
  · simp only [HoonMap.get_put]
    split
    · rfl
    · exact hs.soft k
  · simp only [HoonMap.get_put] at hc
    split at hc
    · cases hc; exact Or.inl rfl
    · exact hs.rin k c hc

theorem softAsk_ssim (o src : Nat) (ned : Need) : SSim (Map := Map) B rg (softAsk o src ned) (softAsk o src ned) := by
  intro s s' hs
  unfold softAsk
  rw [← hs.drop]
  split
  · exact ⟨rfl, hs⟩
  · rw [hs.soft o]
    cases e : HoonMap.get s.soft o with
    | none => exact True.intro
    | some c =>
      refine ⟨rfl, hs.g, fun k => ?_, fun k c' hc => ?_⟩
      · simp only [HoonMap.get_put]
        split
        · rfl
        · exact hs.soft k
      · simp only [HoonMap.get_put] at hc
        split at hc
        · cases hc; exact hs.rin o c e
        · exact hs.rin k c' hc

/-- `head:(~(got by soft.gen) o)` (track L1): the entries differ in the ring only. -/
theorem softHead_ssim (o : Nat) : SSim (Map := Map) B rg (softHead o) (softHead o) := by
  intro s s' hs
  unfold softHead
  rw [hs.soft o]
  cases HoonMap.get s.soft o with
  | none => exact True.intro
  | some c => exact ⟨rfl, hs⟩

theorem softBond_ssim (nex : NextL S) (region : List Nat) : SSim (Map := Map) B rg (softBond nex region) (softBond nex region) := by
  unfold softBond
  cmsim
  intro s s' hs
  dsimp only
  rw [hs.soft]
  cases e : HoonMap.get s.soft nex.th.there with
  | none => exact True.intro
  | some c =>
    refine ⟨rfl, hs.g, fun k => ?_, fun k c' hc => ?_⟩
    · simp only [HoonMap.get_put, HoonMap.get_del]
      split
      · rfl
      · split
        · rfl
        · exact hs.soft k
    · simp only [HoonMap.get_put, HoonMap.get_del] at hc
      split at hc
      · cases hc; exact hs.rin _ c e
      · split at hc
        · cases hc
        · exact hs.rin k c' hc

/-! ## The arms in `CMS` -/

mutual
theorem walkLazyS_ssim {f f0 : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, SSim B rg (f o s) (f0 o s)) :
    ∀ (o : Nat) (l : Lazy S), SSim B rg (walkLazyS f o l) (walkLazyS f0 o l)
  | o, mk s fk bd => by
    have h1 := walkForksS_ssim hf fk
    have h2 := walkBondsS_ssim hf bd
    simp only [walkLazyS]; cmsim
theorem walkForksS_ssim {f f0 : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, SSim B rg (f o s) (f0 o s)) :
    ∀ (l : List ((Nat × Lazy S) × (Nat × Lazy S))), SSim B rg (walkForksS f l) (walkForksS f0 l)
  | [] => by simp only [walkForksS]; cmsim
  | ((oy, y), (on, n)) :: rest => by
    have h1 := walkLazyS_ssim hf oy y
    have h2 := walkLazyS_ssim hf on n
    have h3 := walkForksS_ssim hf rest
    simp only [walkForksS]; cmsim
theorem walkBondsS_ssim {f f0 : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, SSim B rg (f o s) (f0 o s)) :
    ∀ (l : List (Nat × Lazy S)), SSim B rg (walkBondsS f l) (walkBondsS f0 l)
  | [] => by simp only [walkBondsS]; cmsim
  | (o, l) :: rest => by
    have h1 := walkLazyS_ssim hf o l
    have h2 := walkBondsS_ssim hf rest
    simp only [walkBondsS]; cmsim
end

/-- Two lifted steps in a row are one lifted step. -/
theorem liftS_seq {α β : Type} (m : CM Map α) (f : α → CM Map β) :
    (liftS m >>= fun a => liftS (f a) : CMS Map β) = liftS (m >>= f) := by
  funext s
  show ((m s.g).map fun p => (p.1, (⟨p.2, s.soft⟩ : GenSf Map))).bind (fun p => liftS (f p.1) p.2) =
    ((m s.g).bind fun p => f p.1 p.2).map fun p => (p.1, (⟨p.2, s.soft⟩ : GenSf Map))
  cases m s.g <;> rfl

theorem kernS_ssim (o : Nat) (laz : Lazy S) : SSim (Map := Map) B rg (kernS o laz) (kernS o laz) := by
  unfold kernS
  simp only [liftS_seq]
  cmsim

theorem lazyShutS_ssim (o : Nat) (laz : Lazy S) : SSim (Map := Map) B rg (lazyShutS o laz) (lazyShutS o laz) := by
  unfold lazyShutS; cmsim

theorem kerfS_ssim (nex : NextL S) : SSim (Map := Map) B rg (kerfS nex) (kerfS nex) := by
  unfold kerfS; cmsim

theorem crashNeedS_ssim (o : Nat) (atom : Sum Nat Nat) (ned : Need) :
    SSim (Map := Map) B rg (crashNeedS o atom ned) (crashNeedS o atom ned) := by
  unfold crashNeedS; cmsim

theorem medeLoopS_ssim (o : Nat) (som : Noun) (ned : Need) :
    SSim (Map := Map) B rg (medeLoopS o som ned) (medeLoopS o som ned) := by
  fun_induction medeLoopS (Map := Map) o som ned <;> cmsim

theorem medeLS_ssim (th : Jmp) (som : Noun) (laz : Lazy S) : SSim (Map := Map) B rg (medeLS th som laz) (medeLS th som laz) := by
  unfold medeLS; cmsim

theorem collapseGateS_ssim (r o oLaz : Nat) (sur : Sure S) :
    SSim (Map := Map) B rg (collapseGateS r o oLaz sur) (collapseGateS r o oLaz sur) := by
  unfold collapseGateS; cmsim

cm_sim collapseHead by unfold collapseHead; cmsim

theorem collapseLazyAtomLS_ssim (nex : NextL S) :
    SSim (Map := Map) B rg (collapseLazyAtomLS nex) (collapseLazyAtomLS nex) := by
  unfold collapseLazyAtomLS; cmsim

theorem sureNoneS_ssim (o : Nat) (up : Option (Nat × Nat)) (tgt : Need) :
    SSim (Map := Map) B rg (sureNoneS o up tgt) (sureNoneS o up tgt) := by
  unfold sureNoneS; cmsim

theorem sureLoopS_ssim (o : Nat) (up : Option (Nat × Nat)) (ned tgt : Need) :
    SSim (Map := Map) B rg (sureLoopS o up ned tgt) (sureLoopS o up ned tgt) := by
  fun_induction sureLoopS (Map := Map) o up ned tgt <;> cmsim

theorem coerceLazyS_ssim (ned : Need) (o : Nat) (laz : Sure S) (less : Cape) :
    SSim (Map := Map) B rg (coerceLazyS ned o laz less) (coerceLazyS ned o laz less) := by
  unfold coerceLazyS; cmsim

mutual
theorem coerceLazyLS_ssim (ned : Need) (less : Cape) : ∀ (o : Nat) (l : Lazy S),
    SSim (Map := Map) B rg (coerceLazyLS ned less o l) (coerceLazyLS ned less o l)
  | o, mk s f b => by
    have h1 := coerceBondsS_ssim ned less b
    have h2 := coerceForksS_ssim ned less f
    simp only [coerceLazyLS]; cmsim
theorem coerceBondsS_ssim (ned : Need) (less : Cape) : ∀ (l : List (Nat × Lazy S)),
    SSim (Map := Map) B rg (coerceBondsS ned less l) (coerceBondsS ned less l)
  | [] => by simp only [coerceBondsS]; cmsim
  | (o, l) :: rest => by
    have h1 := coerceLazyLS_ssim ned less o l
    have h2 := coerceBondsS_ssim ned less rest
    simp only [coerceBondsS]; cmsim
theorem coerceForksS_ssim (ned : Need) (less : Cape) : ∀ (l : List (ForkE S)),
    SSim (Map := Map) B rg (coerceForksS ned less l) (coerceForksS ned less l)
  | [] => by simp only [coerceForksS]; cmsim
  | ((oy, y), (on, n)) :: rest => by
    have h1 := coerceLazyLS_ssim ned less oy y
    have h2 := coerceLazyLS_ssim ned less on n
    have h3 := coerceForksS_ssim ned less rest
    simp only [coerceForksS]; cmsim
end

section Keys
variable [HoonMapKeys Map]

theorem sixNextForkCS_ssim (cod : Bell → Option Bool) {rp rq rr rp0 rq0 rr0 : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : ∀ g r, SSim B rg (rp g r) (rp0 g r)) (hq : ∀ g r, SSim B rg (rq g r) (rq0 g r))
    (hr : ∀ g r, SSim B rg (rr g r) (rr0 g r)) (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    SSim B rg (sixNextForkCS cod rp rq rr p laz th region) (sixNextForkCS cod rp0 rq0 rr0 p laz th region) := by
  unfold sixNextForkCS; cmsim

theorem sixNextSimpleCS_ssim (cod : Bell → Option Bool) {rp rq rr rp0 rq0 rr0 : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : ∀ g r, SSim B rg (rp g r) (rp0 g r)) (hq : ∀ g r, SSim B rg (rq g r) (rq0 g r))
    (hr : ∀ g r, SSim B rg (rr g r) (rr0 g r)) (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    SSim B rg (sixNextSimpleCS cod rp rq rr p laz th region) (sixNextSimpleCS cod rp0 rq0 rr0 p laz th region) := by
  unfold sixNextSimpleCS; cmsim

theorem sixNextLCS_ssim (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    {rp rq rr rp0 rq0 rr0 : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : ∀ g r, SSim B rg (rp g r) (rp0 g r)) (hq : ∀ g r, SSim B rg (rq g r) (rq0 g r))
    (hr : ∀ g r, SSim B rg (rr g r) (rr0 g r)) (p q r : Nomm) (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    SSim B rg (sixNextLCS cod snd rp rq rr p q r fuel laz th region) (sixNextLCS cod snd rp0 rq0 rr0 p q r fuel laz th region) := by
  induction fuel generalizing laz th region with
  | zero => simp only [sixNextLCS]; cmsim
  | succ fuel ih => simp only [sixNextLCS]; cmsim

end Keys

/-! ## The call -/

theorem callOpR_key (b : Bell) (rin : Option Noun) (k : Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) :
    callOpR b rin (some k) pes subV pro = callOp b (some k) pes subV pro := by
  cases k <;> cases pes <;> rfl

/-- The block of a memo-keyed call (no ring in it). -/
theorem keyBlockS_ssim (hc : ∀ b, CallRel B b (rg b)) (b : Bell) (k : Noun) (subV : List Nat) (goal : CGoalL S) :
    SSim (Map := Map) B rg (keyBlockS b k subV goal) (keyBlockS b k subV goal) := by
  have hk : ∀ (pro : Nat) (j : Jmp), B ⟨[], [callOp b (some k) Option.none subV pro], Termin.hop j⟩
      ⟨[], [callOp b (some k) Option.none subV pro], Termin.hop j⟩ := fun pro j => by
    have h := (hc b).2 (some k) Option.none subV pro j
    rw [callOpR_key, callOpR_key] at h
    exact h
  unfold keyBlockS
  exact StSim.bind' (liftS_ssim (simpleNextL_sim goal)) fun nex => StSim.bind' (kerfS_ssim nex) fun x =>
    liftS_ssim (emit_rel (hk _ _))

theorem callLS_ssim (env : CallEnv) (hc : ∀ b, CallRel B b (env.ring b)) {rp rq rp0 rq0 : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : ∀ g r, SSim B env.ring (rp g r) (rp0 g r)) (hq : ∀ g r, SSim B env.ring (rq g r) (rq0 g r)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    SSim B env.ring (callLS env rp rq p q info sup goal region) (callLS env.noRing rp0 rq0 p q info sup goal region) := by
  unfold callLS CallEnv.noRing
  dsimp only
  cmsim
  all_goals exact hc

section Keys
variable [HoonMapKeys Map]

/-- `runLC` at a leaf (`%0`, `%1`) does not read the environment. -/
theorem runLC_leaf_sim (env : CallEnv) (sup : Option Nomm) (nm : Nomm)
    (h : (∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k) (goal : CGoalL S) (region : List Nat) :
    CMSim (Map := Map) B (runLC env sup nm goal region) (runLC env.noRing sup nm goal region) := by
  rcases h with ⟨ax, rfl⟩ | ⟨k, rfl⟩ <;> (simp only [runLC, runLCG, runLCX]; cmsim)

/-- **The soft run through rings simulates the soft run with no ring**, the entries of
`soft.gen` equal but for the ring. -/
theorem runLCS2_ssim (env : CallEnv) (hc : ∀ b, CallRel B b (env.ring b)) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat),
      SSim (Map := Map) B env.ring (runLCS2 env snd sup nm goal region) (runLCS2 env.noRing snd sup nm goal region) := by
  intro nm
  have h0 : ∀ sup ax (goal : CGoalL S) region, CMSim (Map := Map) B (runLC env sup (Nomm.n0 ax) goal region)
      (runLC env.noRing sup (Nomm.n0 ax) goal region) := fun sup ax => runLC_leaf_sim env sup _ (Or.inl ⟨ax, rfl⟩)
  have h1 : ∀ sup k (goal : CGoalL S) region, CMSim (Map := Map) B (runLC env sup (Nomm.n1 k) goal region)
      (runLC env.noRing sup (Nomm.n1 k) goal region) := fun sup k => runLC_leaf_sim env sup _ (Or.inr ⟨k, rfl⟩)
  induction nm <;> intro sup goal region <;> simp only [runLCS2, noRing_cod, noRing_need, meanKonst_noRing] <;> cmsim
  -- the case `%mean`: the ops `%hce` / `%hme`, `%hcp` / `%hmp` by the constant, and `+soft-new` of kind `%mean`
  all_goals (repeat (first
    | cmsim_step
    | exact softNew_mean_ssim _ _ _ _ _ _ _
    | (refine PlainOps.cons ?_ PlainOps.nil; split <;> rfl)))

end Keys

/-! ## `+soft-emit` -/

theorem post_crash {α : Type} {P : α → Prop} : CMPost (Map := Map) P (crashM : CM Map α) := ⟨fun _ _ _ h => by cases h⟩

theorem plain_softSide {p : Pole} {ops : List Pole} (tops : List (Nat × Nat × Need)) (hp : plainP p = true)
    (ho : PlainOps ops) : PlainOps (softSide p ops tops) := by
  unfold softSide
  split
  · exact PlainOps.nil
  · exact PlainOps.cons hp ho

theorem plain_softMoves (tops : List (Nat × Nat × Need)) : PlainOps (softMoves tops) := by
  intro p hp
  unfold softMoves at hp
  obtain ⟨⟨q, r, ned⟩, -, e⟩ := List.mem_filterMap.mp hp
  dsimp only at e
  split at e
  · split at e
    · cases e
    · cases e; rfl
  · split at e
    · cases e
    · cases e; rfl
  · cases e

theorem softCutM_sim (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (src : Nat),
    CMSim (Map := Map) B (softCutM axs sur k src ned) (softCutM axs sur k src ned)
  | Need.none, src => by simp only [softCutM]; cmsim
  | Need.this r, src => by simp only [softCutM]; cmsim
  | Need.pair h t, src => by
    have ih1 := softCutM_sim axs sur k h
    have ih2 := softCutM_sim axs sur k t
    simp only [softCutM]; cmsim
  | Need.both r h t, src => by
    have ih1 := softCutM_sim axs sur k h
    have ih2 := softCutM_sim axs sur k t
    simp only [softCutM]; cmsim

cm_sim softCutsM by
  rename_i req acc
  fun_induction softCutsM (Map := Map) axs sur k req acc <;> cmsim

instance : PlainFn softMoves := ⟨plain_softMoves⟩

cm_sim softTry by unfold softTry; cmsim

cm_sim reN by
  rename_i n
  fun_induction reN (Map := Map) n <;> cmsim

cm_sim softFlagLoop by
  rename_i tops fla nxt
  fun_induction softFlagLoop (Map := Map) f0 tops fla nxt <;> cmsim

cm_sim softConsM by
  rename_i ned axe k
  fun_induction softConsM (Map := Map) tom ned axe k <;> cmsim

theorem softCutM_post (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (src : Nat),
    CMPost (Map := Map) (fun x => PlainOps x.1) (softCutM axs sur k src ned)
  | Need.none, src => by simp only [softCutM]; exact post_pure PlainOps.nil
  | Need.this r, src => by
    simp only [softCutM]
    split
    · exact post_pure PlainOps.nil
    · split
      · exact post_crash
      · exact post_pure (PlainOps.cons rfl PlainOps.nil)
  | Need.pair h t, src => by
    have ih1 := softCutM_post axs sur k h
    have ih2 := softCutM_post axs sur k t
    have hgo : CMPost (Map := Map) (fun x : List Pole × List (Nat × Nat × Need) => PlainOps x.1) (do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :=
      post_bind (fun _ => True) (post_triv _) fun rh _ => post_bind (fun _ => True) (post_triv _) fun rt _ =>
        post_bind (fun x => PlainOps x.1) (ih1 rh) fun x hx => post_bind (fun x => PlainOps x.1) (ih2 rt) fun y hy =>
          post_pure (PlainOps.cons rfl (PlainOps.append (plain_softSide _ rfl hx) (plain_softSide _ rfl hy)))
    simp only [softCutM]
    split
    · exact post_pure PlainOps.nil
    · split
      · exact post_crash
      · exact post_pure PlainOps.nil
      · exact hgo
    · exact hgo
  | Need.both r h t, src => by
    have ih1 := softCutM_post axs sur k h
    have ih2 := softCutM_post axs sur k t
    have hgo : CMPost (Map := Map) (fun x : List Pole × List (Nat × Nat × Need) => PlainOps x.1)
        (if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh h
        let (ot, tt) ← softCutM axs sur k rt t
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) := by
      split
      · exact post_crash
      · exact post_bind (fun _ => True) (post_triv _) fun rh _ => post_bind (fun _ => True) (post_triv _) fun rt _ =>
          post_bind (fun x => PlainOps x.1) (ih1 rh) fun x hx => post_bind (fun x => PlainOps x.1) (ih2 rt) fun y hy =>
            post_pure (PlainOps.cons rfl (PlainOps.cons rfl
              (PlainOps.append (plain_softSide _ rfl hx) (plain_softSide _ rfl hy))))
    simp only [softCutM]
    split
    · exact post_pure PlainOps.nil
    · split
      · exact post_crash
      · exact post_pure PlainOps.nil
      · exact hgo
    · exact hgo

theorem softCutsM_post (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) : ∀ (req : List (Nat × Need))
    (acc : List Pole × List (Nat × Nat × Need)), PlainOps acc.1 →
    CMPost (Map := Map) (fun x => PlainOps x.1) (softCutsM axs sur k req acc)
  | [], acc, ha => by simp only [softCutsM]; exact post_pure ha
  | (src, ned) :: rest, acc, ha => by
    simp only [softCutsM]
    exact post_bind (fun x => PlainOps x.1) (softCutM_post axs sur k ned src) fun x hx =>
      softCutsM_post axs sur k rest _ (PlainOps.append hx ha)

theorem softConsM_post (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock),
    CMPost (Map := Map) (fun x => PlainOps x.1) (softConsM tom ned axe k) := by
  intro ned axe k
  fun_induction softConsM (Map := Map) tom ned axe k
  all_goals first
    | exact post_pure PlainOps.nil
    | exact post_crash
    | exact post_bind (fun _ => True) (post_triv _) fun _ _ => post_pure (PlainOps.cons rfl PlainOps.nil)
    | exact post_bind (fun _ => True) (post_triv _) fun r _ => by
        split
        · exact post_pure (PlainOps.cons rfl PlainOps.nil)
        · exact post_crash
    | exact post_bind (fun x => PlainOps x.1) (by assumption) fun x hx => by
        rcases x with ⟨oh, rh⟩
        exact post_bind (fun x => PlainOps x.1) (by assumption) fun y hy => by
          rcases y with ⟨ot, rt⟩
          exact post_bind (fun _ => True) (post_triv _) fun r _ =>
            post_pure (PlainOps.append (PlainOps.append hx hy) (PlainOps.cons rfl PlainOps.nil))

/-! ### `+coerce-soft` (the pessimized finish) -/

/-- The walk of `+coerce-soft` touches no block. -/
theorem coerceSoftW_sim : ∀ (np : NeedOrd) (ned : Need) (req : List (Nat × Need)),
    CMSim (Map := Map) B (coerceSoftW np ned req) (coerceSoftW np ned req)
  | NeedOrd.none, ned, req => by unfold coerceSoftW; cmsim
  | NeedOrd.this, ned, req => by unfold coerceSoftW; cmsim
  | NeedOrd.pair p q, ned, req => by
    have h1 := coerceSoftW_sim p
    have h2 := coerceSoftW_sim q
    unfold coerceSoftW; cmsim
  | NeedOrd.both p q, ned, req => by
    have h1 := coerceSoftW_sim p
    have h2 := coerceSoftW_sim q
    unfold coerceSoftW; cmsim

/-- **`+coerce-soft` of a bell with the ring `rin` and with none** (track V3): the same but for
the ring of the jump of `fail` to the bell's own subject version, which `CallRel` relates. -/
theorem coerceSoftM_sim (b : Bell) (rin : Option Noun) (hc : CallRel B b rin) (np : NeedOrd) (ned : Need) (o : Nat) :
    CMSim (Map := Map) B (coerceSoftM b rin np ned o) (coerceSoftM b Option.none np ned o) := by
  unfold coerceSoftM
  refine CMSim.bind' (coerceSoftW_sim np ned []) fun ⟨nd, req⟩ => CMSim.bindGet fun g g' hg => ?_
  simp only [hg.drop]
  split
  · exact CMSim.pure' _
  · refine CMSim.bindPost (softConsM_sim [] nd 1 b.less) (softConsM_post [] nd 1 b.less) fun ⟨kon, rub⟩ hk => ?_
    have hb := BlobRel.body (B := B) kon [] (hc.1 (some rub) []) hk PlainOps.nil
    simp only [List.append_nil] at hb
    exact CMSim.bind' (emit_rel hb) fun fail =>
      CMSim.bind' (List.foldlM_sim (fun nxt x => monoTryCall_sim x.2 nxt x.1 fail) req o) fun _ => CMSim.pure' _

/-! ### `+soft-free` reads the erasure of the blocks -/

theorem poleRegs_erase (p : Pole) : Opt.poleRegs (eraseP p) = Opt.poleRegs p := by cases p <;> rfl

theorem finNext_erase (t : Termin) : finNext (eraseT t) = finNext t := by cases t <;> rfl

theorem softFreeF_erase {bl bl' : Map Blob}
    (h : ∀ k, (HoonMap.get bl k).map eraseB = (HoonMap.get bl' k).map eraseB) (las : Nat) (dfn : List Nat) :
    ∀ (n : Nat) (todo seen : List Nat), softFreeF bl las dfn n todo seen = softFreeF bl' las dfn n todo seen
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, i :: todo, seen => by
    simp only [softFreeF]
    split
    · exact softFreeF_erase h las dfn n todo seen
    · have e := h i
      cases e1 : HoonMap.get bl i with
      | none => cases e2 : HoonMap.get bl' i with
        | none => rfl
        | some y => rw [e1, e2] at e; cases e
      | some b => cases e2 : HoonMap.get bl' i with
        | none => rw [e1, e2] at e; cases e
        | some b' =>
          rw [e1, e2] at e
          have eb : eraseB b = eraseB b' := Option.some.inj e
          have hany : ∀ l : List Pole, l.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) =
              (l.map eraseP).any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) := fun l => by
            induction l with
            | nil => rfl
            | cons p l ih => simp only [List.map_cons, List.any_cons, poleRegs_erase, ih]
          have h1 : b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) =
              b'.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) := by
            rw [hany b.body, hany b'.body, show b.body.map eraseP = b'.body.map eraseP from congrArg Blob.body eb]
          have h2 : finNext b.fin = finNext b'.fin := by
            rw [← finNext_erase, ← finNext_erase b'.fin]
            exact congrArg finNext (congrArg Blob.fin eb)
          simp only [h1, h2]
          split
          · rfl
          · split
            · rfl
            · exact softFreeF_erase h las dfn n _ _

/-! ### The whole of `+soft-emit`, `+soft-done` -/

/-- The jump of an end `[%hop ~ *]`. -/
def finJ : Termin → Option Jmp
  | Termin.hop t => if t.args = [] then some t else Option.none
  | _ => Option.none

theorem finJ_some {x : Termin} {t : Jmp} (h : finJ x = some t) : x = Termin.hop t := by
  cases x with
  | hop t' =>
    simp only [finJ] at h
    split at h
    · cases h; rfl
    · cases h
  | _ => simp [finJ] at h

/-- `hopOf` through `finJ`, at either test of the body. -/
theorem hopOf_finJ (o : Nat) (bd : Bool) (g : Gen Map) :
    hopOf o bd g = (HoonMap.get g.blocks o).bind fun b =>
      if b.par = [] ∧ (bd = true ∨ b.body = []) then (finJ b.fin).map fun t => ((b, t), g) else Option.none := by
  unfold hopOf
  cases HoonMap.get g.blocks o with
  | none => rfl
  | some b =>
    obtain ⟨par, body, fin⟩ := b
    simp only [Option.bind_some]
    split
    · cases fin with
      | hop t => simp only [finJ]; split <;> rfl
      | _ => rfl
    · rfl

/-- `hopOf` without the block: the jump of a block `[~ ~ %hop ~ *]`. -/
def hopJ (o : Nat) : CM Map Jmp := fun g =>
  (HoonMap.get g.blocks o).bind fun b =>
    if b.par = [] ∧ b.body = [] then (finJ b.fin).map fun t => (t, g) else Option.none

theorem hopOf_eq (o : Nat) :
    hopOf (Map := Map) o false = (hopJ o >>= fun t => pure ((⟨[], [], Termin.hop t⟩ : Blob), t)) := by
  funext g
  rw [bind_apply, hopOf_finJ]
  unfold hopJ
  cases HoonMap.get g.blocks o with
  | none => rfl
  | some b =>
    obtain ⟨par, body, fin⟩ := b
    simp only [Option.bind_some]
    by_cases h : par = [] ∧ body = []
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, or_true, if_true]
      cases e : finJ fin with
      | none => rfl
      | some t => rw [finJ_some e]; rfl
    · have h' : ¬ (par = [] ∧ (false = true ∨ body = [])) := fun ⟨a, b⟩ => h ⟨a, b.resolve_left Bool.false_ne_true⟩
      simp only [if_neg h, if_neg h']
      rfl

theorem hopOf_bind {β : Type} (o : Nat) (f : Blob × Jmp → CM Map β) :
    (hopOf o false >>= f) = (hopJ o >>= fun t => f ((⟨[], [], Termin.hop t⟩ : Blob), t)) := by
  rw [hopOf_eq, bind_assoc]
  simp only [pure_bind]

theorem finJ_nohop {fin : Termin} (h : ∀ t, fin ≠ Termin.hop t) : finJ fin = Option.none := by
  cases fin with
  | hop t => exact absurd rfl (h t)
  | _ => rfl

theorem hopJ_sim (hE : ∀ b b', B b b' → eraseB b = eraseB b') (o : Nat) : CMSim (Map := Map) B (hopJ o) (hopJ o) := by
  intro g g' hg
  unfold hopJ
  have h := hg.blocks o
  cases e1 : HoonMap.get g.blocks o with
  | none => cases e2 : HoonMap.get g'.blocks o with
    | none => exact True.intro
    | some y => rw [e1, e2] at h; exact h.elim
  | some b => cases e2 : HoonMap.get g'.blocks o with
    | none => rw [e1, e2] at h; exact h.elim
    | some b' =>
      rw [e1, e2] at h
      have eb := hE b b' h
      have hp : b.par = b'.par := by
        have e0 := congrArg Blob.par eb
        exact e0
      have hb : (b.body = []) = (b'.body = []) := by
        have e3 : b.body.map eraseP = b'.body.map eraseP := congrArg Blob.body eb
        apply propext
        constructor
        · intro hh; rw [hh] at e3; exact List.map_eq_nil_iff.mp e3.symm
        · intro hh; rw [hh] at e3; exact List.map_eq_nil_iff.mp e3
      have hf : finJ b.fin = finJ b'.fin := by
        rcases BlobRel.hopCases h with ⟨t, h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [finJ_nohop h1, finJ_nohop h2]
      simp only [Option.bind_some, hp, hb, hf]
      split
      · cases finJ b'.fin with
        | none => exact True.intro
        | some t => exact ⟨rfl, hg⟩
      · exact True.intro

/-- Blocks related by a relation that keeps the erasure have the same erasures. -/
theorem genRel_erase (hE : ∀ b b', B b b' → eraseB b = eraseB b') {g g' : Gen Map} (hg : GenRel B g g') (k : Nat) :
    (HoonMap.get g.blocks k).map eraseB = (HoonMap.get g'.blocks k).map eraseB := by
  have h := hg.blocks k
  cases e1 : HoonMap.get g.blocks k with
  | none => cases e2 : HoonMap.get g'.blocks k with
    | none => rfl
    | some y => rw [e1, e2] at h; exact h.elim
  | some x => cases e2 : HoonMap.get g'.blocks k with
    | none => rw [e1, e2] at h; exact h.elim
    | some y => rw [e1, e2] at h; exact congrArg some (hE x y h)

/-- A step that reads a block (`+got:by`) and goes on: the two blocks are related. -/
theorem blobAt_bind_sim {β : Type} (o : Nat) {f f0 : Blob → CM Map β}
    (h : ∀ b b', B b b' → CMSim (Map := Map) B (f b) (f0 b')) :
    CMSim (Map := Map) B (blobAt o >>= f) (blobAt o >>= f0) := by
  intro g g' hg
  have hb := hg.blocks o
  rw [bind_apply, bind_apply]
  unfold blobAt
  cases e1 : HoonMap.get g.blocks o with
  | none => cases e2 : HoonMap.get g'.blocks o with
    | none => exact True.intro
    | some y => rw [e1, e2] at hb; exact hb.elim
  | some b => cases e2 : HoonMap.get g'.blocks o with
    | none => rw [e1, e2] at hb; exact hb.elim
    | some b' => rw [e1, e2] at hb; exact h b b' hb g g' hg

/-- **The head of a soft call read with its body** (`hopOf o true`, track L1) and a step after it:
the two blocks are related and end in the same `%hop`. -/
theorem hopOfT_bind_sim {β : Type} (o : Nat) {f f0 : Blob × Jmp → CM Map β}
    (h : ∀ b b' t, B b b' → b.par = [] → b.fin = Termin.hop t → b'.fin = Termin.hop t →
      CMSim (Map := Map) B (f (b, t)) (f0 (b', t))) :
    CMSim (Map := Map) B (hopOf o true >>= f) (hopOf o true >>= f0) := by
  intro g g' hg
  have hb := hg.blocks o
  rw [bind_apply, bind_apply, hopOf_finJ, hopOf_finJ]
  cases e1 : HoonMap.get g.blocks o with
  | none => cases e2 : HoonMap.get g'.blocks o with
    | none => exact True.intro
    | some y => rw [e1, e2] at hb; exact hb.elim
  | some b => cases e2 : HoonMap.get g'.blocks o with
    | none => rw [e1, e2] at hb; exact hb.elim
    | some b' =>
      rw [e1, e2] at hb
      have hf : finJ b.fin = finJ b'.fin := by
        rcases BlobRel.hopCases hb with ⟨t, h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [finJ_nohop h1, finJ_nohop h2]
      by_cases hp : b.par = []
      · have hp' : b'.par = [] := (BlobRel.par hb).symm.trans hp
        simp only [Option.bind_some, hp, hp', true_or, and_self, if_true, ← hf]
        cases e3 : finJ b.fin with
        | none => exact True.intro
        | some t =>
          have h1 := finJ_some e3
          exact h b b' t hb hp h1 ((BlobRel.hop hb t).1 h1) g g' hg
      · have hp' : ¬ b'.par = [] := fun h => hp ((BlobRel.par hb).trans h)
        simp only [Option.bind_some, hp, hp', false_and, if_false]
        exact True.intro

theorem hopJmp_nohop {fin : Termin} (h : ∀ t, fin ≠ Termin.hop t) : hopJmp fin = Option.none := by
  cases fin with
  | hop t => exact absurd rfl (h t)
  | _ => rfl

/-- Two related blocks end in the same `%hop`, or in none. -/
theorem hopJmp_rel {b b' : Blob} (h : B b b') : hopJmp b.fin = hopJmp b'.fin := by
  rcases BlobRel.hopCases h with ⟨t, e1, e2⟩ | ⟨n1, n2⟩
  · rw [e1, e2]
  · rw [hopJmp_nohop n1, hopJmp_nohop n2]

/-- **The `%mean` branch of `+soft-emit`** on related states: it reads the prologue's block and the
epilogue's (parameters, the `%hop`), keeps the body of the first and copies the second. -/
theorem softEmitMean_sim (aux : Option (Nat × Noun)) (out plain : Nat) {flag flag0 : Nat → CM Map Nat}
    (hf : ∀ fail, CMSim (Map := Map) B (flag fail) (flag0 fail)) (kon : List Pole) (rub : Nat) (hk : PlainOps kon) :
    CMSim (Map := Map) B (softEmitMean aux out plain flag kon rub) (softEmitMean aux out plain flag0 kon rub) := by
  unfold softEmitMean
  rcases aux with _ | ⟨epil, body⟩
  · exact CMSim.crashM'
  · dsimp only
    refine CMSim.bind' re_sim fun rum => CMSim.bind' (emit_sim _ _ _ PlainOps.nil rfl) fun join =>
      CMSim.bind' (emit_sim _ _ _ (PlainOps.append hk (PlainOps.cons rfl PlainOps.nil)) rfl) fun fail =>
      blobAt_bind_sim _ fun pla pla' hp => ?_
    rw [← BlobRel.par hp, ← hopJmp_rel hp]
    split
    · exact CMSim.crashM'
    · have hpl : B ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩ ⟨[], pla'.body, Termin.hop ⟨[Option.none], join⟩⟩ :=
        BlobRel.setFin (B := B) (Termin.hop ⟨[Option.none], join⟩) (BlobRel.setPar (B := B) [] hp) rfl
      refine CMSim.bind' (emir_rel _ hpl) fun _ => CMSim.bind' (hf fail) fun f => blobAt_bind_sim _ fun epi epi' he => ?_
      rw [← BlobRel.par he, ← hopJmp_rel he]
      split
      · exact CMSim.crashM'
      · rename_i hn
        obtain ⟨t, ht⟩ : ∃ t, epi.fin = Termin.hop t := by
          cases hfin : epi.fin with
          | hop t => exact ⟨t, rfl⟩
          | _ => exact absurd (Or.inr (by rw [hfin]; rfl)) hn
        have ht' : epi'.fin = Termin.hop t := (BlobRel.hop he t).1 ht
        rw [ht, ht']
        exact CMSim.bind' (emit_rel he) fun epa =>
          CMSim.bind' (emit_sim _ _ _ (PlainOps.cons rfl PlainOps.nil) rfl) fun epb =>
          emir_sim _ _ _ _ PlainOps.nil rfl

/-- **`flag` on two lists of ops whose blocks are related** however plain ops and a plain end are
put after them (track L1: the ops of `+soft-emit` start with the head's own body). -/
theorem softFlag_rel (s : SoftCall) {ops ops0 : List Pole}
    (hops : ∀ X F, PlainOps X → plainT F = true → B ⟨[], ops ++ X, F⟩ ⟨[], ops0 ++ X, F⟩)
    (tries : List (Nat × Nat × Need)) (ht lt : Jmp) (fail : Nat) :
    CMSim (Map := Map) B (softFlag s ops tries ht lt fail) (softFlag s ops0 tries ht lt fail) := by
  unfold softFlag
  refine CMSim.bind' re_sim fun f0 => CMSim.bind' (reN_sim _) fun fla =>
    CMSim.bind' (softFlagLoop_sim _ _ _ _) fun p => ?_
  obtain ⟨first, f⟩ := p
  exact CMSim.bind' (emir_rel _ (hops _ _ (PlainOps.cons rfl PlainOps.nil) rfl)) fun _ =>
    CMSim.bind' (emir_sim _ _ _ _ PlainOps.nil rfl) fun _ => CMSim.pure' _

section Keys
variable [HoonMapKeys Map]

/-- **`+soft-emit` of an entry with the ring of `rg` and of the entry with none**: the same but
for the ring ops of the pessimistic call (an entry of kind `%mean`, 2, has no call: any `rin`). -/
theorem softEmit_sim (hK : KeysCongr Map) (hE : ∀ b b', B b b' → eraseB b = eraseB b') (hc : ∀ b, CallRel B b (rg b))
    (o kin : Nat) (b : Bell) (rin : Option Noun) (hr : kin = 2 ∨ rin = rg b) (ned : Need) (sur : NeedOrd)
    (plain head last pro out : Nat) (aux : Option (Nat × Noun)) (req : List (Nat × Need)) :
    CMSim (Map := Map) B (softEmit o ⟨kin, b, rin, ned, sur, plain, head, last, pro, out, aux, req⟩)
      (softEmit o ⟨kin, b, Option.none, ned, sur, plain, head, last, pro, out, aux, req⟩) := by
  have hhop := hopJ_sim (Map := Map) hE
  have hfree : ∀ (g g' : Gen Map), GenRel B g g' → ∀ (las : Nat) (dfn todo seen : List Nat),
      softFreeF g.blocks las dfn (softFuel g.blocks) todo seen =
        softFreeF g'.blocks las dfn (softFuel g'.blocks) todo seen := by
    intro g g' hg las dfn todo seen
    have e : softFuel g.blocks = softFuel g'.blocks := by
      unfold softFuel
      rw [hK g.blocks g'.blocks fun k => (hg.blocks k).isSome_eq]
    rw [e]
    exact softFreeF_erase (genRel_erase hE hg) las dfn _ todo seen
  -- the head is read with its body (track L1): the two heads are related, not equal
  have hops_of : ∀ (opsC : List Pole) (topsC : List (Nat × Nat × Need)) (hd hd' : Blob), PlainOps opsC → B hd hd' →
      hd.par = [] → ∀ X F, PlainOps X → plainT F = true →
        B ⟨[], hd.body ++ (opsC ++ softMoves topsC) ++ X, F⟩ ⟨[], hd'.body ++ (opsC ++ softMoves topsC) ++ X, F⟩ := by
    intro opsC topsC hd hd' hp hb hp0 X F hX hF
    have h1 := BlobRel.setFin (B := B) F (BlobRel.setPar (B := B) []
      (BlobRel.body (B := B) [] (opsC ++ softMoves topsC ++ X) hb PlainOps.nil
        (PlainOps.append (PlainOps.append hp (plain_softMoves topsC)) hX))) hF
    have e1 : hd.body ++ (opsC ++ softMoves topsC) ++ X = [] ++ hd.body ++ (opsC ++ softMoves topsC ++ X) := by
      simp only [List.nil_append, List.append_assoc]
    have e2 : hd'.body ++ (opsC ++ softMoves topsC) ++ X = [] ++ hd'.body ++ (opsC ++ softMoves topsC ++ X) := by
      simp only [List.nil_append, List.append_assoc]
    rw [e1, e2]
    exact h1
  rcases hr with rfl | rfl
  · simp only [softEmit, hopOf_bind, if_true]
    split
    · exact CMSim.pure' _
    refine CMSim.bindPost (softCutsM_sim _ _ _ _ _) (softCutsM_post _ _ _ _ _ PlainOps.nil) fun p hp => ?_
    obtain ⟨opsC, topsC⟩ := p
    dsimp only
    refine hopOfT_bind_sim _ fun hd hd' t hb hp0 hf hf' => ?_
    dsimp only
    have hops := hops_of opsC topsC hd hd' hp hb hp0
    have hem : CMSim (Map := Map) B (emir head ⟨[], hd.body ++ (opsC ++ softMoves topsC), hd.fin⟩)
        (emir head ⟨[], hd'.body ++ (opsC ++ softMoves topsC), hd'.fin⟩) := by
      rw [hf, hf']
      have h1 := hops [] (Termin.hop t) PlainOps.nil rfl
      simp only [List.append_nil] at h1
      exact emir_rel _ h1
    have hfl := softFlag_rel (B := B) (Map := Map) ⟨2, b, rin, ned, sur, plain, head, last, pro, out, aux, req⟩ hops
    have hfl0 := softFlag_rel (B := B) (Map := Map) ⟨2, b, Option.none, ned, sur, plain, head, last, pro, out, aux, req⟩ hops
    repeat (first | exact hem | exact hfl _ _ _ _ | exact hfl0 _ _ _ _ | cmsim_step)
  · simp only [softEmit, hopOf_bind]
    split
    · exact CMSim.pure' _
    refine CMSim.bindPost (softCutsM_sim _ _ _ _ _) (softCutsM_post _ _ _ _ _ PlainOps.nil) fun p hp => ?_
    obtain ⟨opsC, topsC⟩ := p
    dsimp only
    refine hopOfT_bind_sim _ fun hd hd' t hb hp0 hf hf' => ?_
    dsimp only
    have hops := hops_of opsC topsC hd hd' hp hb hp0
    have hem : CMSim (Map := Map) B (emir head ⟨[], hd.body ++ (opsC ++ softMoves topsC), hd.fin⟩)
        (emir head ⟨[], hd'.body ++ (opsC ++ softMoves topsC), hd'.fin⟩) := by
      rw [hf, hf']
      have h1 := hops [] (Termin.hop t) PlainOps.nil rfl
      simp only [List.append_nil] at h1
      exact emir_rel _ h1
    have hfl := softFlag_rel (B := B) (Map := Map) ⟨kin, b, rg b, ned, sur, plain, head, last, pro, out, aux, req⟩ hops
    repeat (first | exact hem | exact hfl _ _ _ _ | cmsim_step)
    apply CMSim.bindGet
    intro g g' hg
    rw [hfree g g' hg]
    repeat (first | exact hem | exact hfl _ _ _ _ | cmsim_step)

/-- The loop of `+soft-done`. -/
theorem softDoneL_sim (hK : KeysCongr Map) (hE : ∀ b b', B b b' → eraseB b = eraseB b') (hc : ∀ b, CallRel B b (rg b)) :
    ∀ (L : List (Nat × SoftCall)), (∀ x ∈ L, x.2.kin = 2 ∨ x.2.rin = rg x.2.b) →
      CMSim (Map := Map) B (softDoneL softEmit L) (softDoneL softEmit (L.map fun x => (x.1, stripS x.2)))
  | [], _ => by simp only [softDoneL, List.map_nil]; exact CMSim.pure' _
  | (o, s) :: rest, h => by
    simp only [softDoneL, List.map_cons]
    have h1 : s.kin = 2 ∨ s.rin = rg s.b := h (o, s) List.mem_cons_self
    obtain ⟨kin, b, rin, ned, sur, plain, head, last, pro, out, aux, req⟩ := s
    exact CMSim.bind' (softEmit_sim hK hE hc o kin b rin h1 ned sur plain head last pro out aux req) fun _ =>
      softDoneL_sim hK hE hc rest fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- **What the model asks of the listing of `soft.gen`** (`+tap:by`): it maps with the values,
and its pairs are those of the map. -/
structure TapMap (tapS : Map SoftCall → List (Nat × SoftCall)) : Prop where
  map : ∀ (f : SoftCall → SoftCall) (m m' : Map SoftCall), (∀ k, HoonMap.get m' k = (HoonMap.get m k).map f) →
    tapS m' = (tapS m).map fun x => (x.1, f x.2)
  mem : ∀ (m : Map SoftCall) (x : Nat × SoftCall), x ∈ tapS m → HoonMap.get m x.1 = some x.2

/-- `+soft-done` on related states. -/
theorem softDone_sim (hK : KeysCongr Map) (hE : ∀ b b', B b b' → eraseB b = eraseB b') (hc : ∀ b, CallRel B b (rg b))
    {tapS : Map SoftCall → List (Nat × SoftCall)} (hTap : TapMap tapS) {s s' : GenSf Map} (h : GenSfRel B rg s s') :
    OptRel (GenRel B) (softDone softEmit tapS s) (softDone softEmit tapS s') := by
  unfold softDone
  rw [← h.drop]
  split
  · exact h.g
  · rw [hTap.map stripS s.soft s'.soft h.soft]
    have h1 := softDoneL_sim hK hE hc (tapS s.soft) (fun x hx => h.rin x.1 x.2 (hTap.mem _ x hx)) s.g s'.g h.g
    generalize softDoneL softEmit (tapS s.soft) s.g = r1 at h1 ⊢
    generalize softDoneL softEmit ((tapS s.soft).map fun x => (x.1, stripS x.2)) s'.g = r0 at h1 ⊢
    rcases r1 with _ | ⟨u, g1⟩ <;> rcases r0 with _ | ⟨u0, g1'⟩
    · exact True.intro
    · exact h1.elim
    · exact h1.elim
    · exact h1.2

/-- **The end of `finish` through rings and with none** (track V3), at every `pes`: at `none`
`+to-straight` of related blocks; at a pessimized need `+coerce-soft`, whose jump to the bell's own
subject version has the bell's ring of `env` (`coerceSoftM_sim` by `callRel_rings`). -/
theorem finPes_rings (hK : KeysCongr Map) (env : CallEnv) (pes : Option (Bell × NeedOrd)) (ned : Need) (o : Nat)
    {g g' : Gen Map} (hg : GenRel (BRing env.rings fun _ => Option.none) g g') :
    RingsRel env.rings (fun _ => Option.none) (finPes env.ring pes ned o g) (finPes env.noRing.ring pes ned o g') := by
  rcases pes with _ | ⟨b, np⟩
  · simp only [finPes_none]
    rw [hg.cond]
    exact ringStraight hK _ _ _ _ _ hg.blocks
  · have h := coerceSoftM_sim b (env.ring b) (callRel_rings env b) np ned o g g' hg
    show RingsRel _ _ ((coerceSoftM b (env.ring b) np ned o g).bind fun x => toStraightF x.2.cond x.2.blocks x.1.1 x.1.2)
      ((coerceSoftM b Option.none np ned o g').bind fun x => toStraightF x.2.cond x.2.blocks x.1.1 x.1.2)
    generalize coerceSoftM b (env.ring b) np ned o g = r1 at h ⊢
    generalize coerceSoftM b Option.none np ned o g' = r0 at h ⊢
    rcases r1 with _ | ⟨⟨nd, first⟩, g1⟩ <;> rcases r0 with _ | ⟨⟨nd0, first0⟩, g1'⟩
    · exact ringsRel_none _ _
    · exact h.elim
    · exact h.elim
    obtain ⟨he, hg1⟩ := h
    cases he
    simp only [Option.bind_some]
    rw [hg1.cond]
    exact ringStraight hK _ _ _ _ _ hg1.blocks

/-- **The final pass of the soft model through rings and with none**: the soft `RingEraseF`, the
ring compile has the rings of `env` in every block, the other none; at every end `pes` (track
V3: the pessimized finish `+coerce-soft` too, `finPes_rings`). -/
theorem ringsS (hK : KeysCongr Map) {tapS : Map SoftCall → List (Nat × SoftCall)} (hTap : TapMap tapS) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun))
    (pes : Option (Bell × NeedOrd)) :
    RingsRel env.rings (fun _ => Option.none) (finishLFCS2 (S := S) (Map := Map) env snd tapS nm ord less bake pes)
      (finishLFCS2 (S := S) env.noRing snd tapS nm ord less bake pes) := by
  have hE : ∀ b b', BRing env.rings (fun _ => Option.none) b b' → eraseB b = eraseB b' := fun _ _ h => h.1
  have hc := callRel_rings env
  have h0 : GenSfRel (Map := Map) (BRing env.rings fun _ => Option.none) env.ring (GenSf.ofGen gen0) (GenSf.ofGen gen0) :=
    ⟨genRel_gen0, (fun k => by
      show HoonMap.get (HoonMap.empty : Map SoftCall) k = (HoonMap.get (HoonMap.empty : Map SoftCall) k).map stripS
      rw [HoonMap.get_empty]; rfl), (fun k c h => by
      have h' : HoonMap.get (HoonMap.empty : Map SoftCall) k = some c := h
      rw [HoonMap.get_empty] at h'; cases h')⟩
  have h1 := runLCS2_ssim (S := S) env hc snd nm Option.none CGoalL.done [] _ _ h0
  unfold finishLFCS2
  generalize runLCS2 env snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen (gen0 : Gen Map)) = r1 at h1 ⊢
  generalize runLCS2 env.noRing snd Option.none nm (CGoalL.done : CGoalL S) [] (GenSf.ofGen (gen0 : Gen Map)) = r0 at h1 ⊢
  rcases r1 with _ | ⟨nex, s1⟩ <;> rcases r0 with _ | ⟨nex0, s1'⟩
  · exact ringsRel_none _ _
  · exact h1.elim
  · exact h1.elim
  obtain ⟨rfl, hs1⟩ := h1
  simp only [Option.bind_some]
  split
  · exact ringsRel_none _ _
  have h2 := needOrdAllocRegs_sim (B := BRing env.rings fun _ => Option.none) ord s1.g s1'.g hs1.g
  generalize needOrdAllocRegs ord s1.g = r1 at h2 ⊢
  generalize needOrdAllocRegs ord s1'.g = r0 at h2 ⊢
  rcases r1 with _ | ⟨nf, g2⟩ <;> rcases r0 with _ | ⟨nf0, g2'⟩
  · exact ringsRel_none _ _
  · exact h2.elim
  · exact h2.elim
  obtain ⟨rfl, hg2⟩ := h2
  simp only [Option.bind_some]
  have h3 := coerceLazyLS_ssim (S := S) (B := BRing env.rings fun _ => Option.none) (rg := env.ring) nf less
    nex.th.there nex.laz ⟨g2, s1.soft⟩ ⟨g2', s1'.soft⟩ ⟨hg2, hs1.soft, hs1.rin⟩
  generalize coerceLazyLS nf less nex.th.there nex.laz (⟨g2, s1.soft⟩ : GenSf Map) = r1 at h3 ⊢
  generalize coerceLazyLS nf less nex.th.there nex.laz (⟨g2', s1'.soft⟩ : GenSf Map) = r0 at h3 ⊢
  rcases r1 with _ | ⟨u, s3⟩ <;> rcases r0 with _ | ⟨u0, s3'⟩
  · exact ringsRel_none _ _
  · exact h3.elim
  · exact h3.elim
  obtain ⟨-, hs3⟩ := h3
  simp only [Option.bind_some]
  have h4 := softDone_sim hK hE hc hTap hs3
  generalize softDone softEmit tapS s3 = r1 at h4 ⊢
  generalize softDone softEmit tapS s3' = r0 at h4 ⊢
  rcases r1 with _ | g4 <;> rcases r0 with _ | g4'
  · exact ringsRel_none _ _
  · exact h4.elim
  · exact h4.elim
  simp only [Option.bind_some]
  have h5 := addOps_sim (B := BRing env.rings fun _ => Option.none) nex.th.there
    ((bake nf).2.map fun (r, v) => Pole.imm v r) (PlainOps.map _ (fun _ => rfl) _) g4 g4' h4
  generalize addOps nex.th.there ((bake nf).2.map fun (r, v) => Pole.imm v r) g4 = r1 at h5 ⊢
  generalize addOps nex.th.there ((bake nf).2.map fun (r, v) => Pole.imm v r) g4' = r0 at h5 ⊢
  rcases r1 with _ | ⟨u, g5⟩ <;> rcases r0 with _ | ⟨u0, g5'⟩
  · exact ringsRel_none _ _
  · exact h5.elim
  · exact h5.elim
  obtain ⟨-, hg5⟩ := h5
  simp only [Option.bind_some]
  exact finPes_rings hK env pes _ _ hg5

end Keys

end Comp
end SkaModel
end Formalization

open Formalization SkaModel Comp in
#check @Comp.coerceSoftW_sim
open Formalization SkaModel Comp in
#check @Comp.coerceSoftM_sim
open Formalization SkaModel Comp in
#check @Comp.finPes_rings
open Formalization SkaModel Comp in
#check @Comp.ringsS
