import lemmas.Compiler.CompRunAllNormSoft
import lemmas.Compiler.CompSccLoopSoftOk
import lemmas.Ska.RunTotalSrc
import lemmas.Ska.SoftWalkNodes

/-!
# The needs of `req` are in the author's normal form (track W23)

`Comp.ReqCut` (`Ska/RunTotalEmit.lean`) asks of each requirement `(src, ned)` of a soft entry that
`src` is not the top register of `ned` and that `ned` is `OrdAlloc` (what `+need-ord-alloc-regs`
accepts at the tries of `+soft-cut`).  Here the second half is a THEOREM where `+soft-done` starts,
`reqOA_fin`:

* every need `+soft-ask` records is `OrdAlloc`: it is `+sure-require-look` of a sure need of a
  clean lazy need (`oa_sureRequireLook`: `+sure-require-look` keeps `OrdAlloc`), a part of one
  (`+mede`'s loop), or `fromPath` of a part that is not `[%none ~]` (`sure-loop`'s `.up`,
  `oa_fromPath`);
* the lazy needs the run walks with `+kern`, `+mede` and `+collapse-lazy-atom` are clean: the goal's,
  `+simple-next` of it, or the fork lazy of `%6` made of the runs of its branches (`cln_allS2`, the
  arms of `CompRunAllNormArms.lean`);
* so every step of the run keeps `SoftAll ReqOA` from a clean goal (`kcsOA_runLCS2`, an induction
  over the nomm reading the cleanness of the parts' results from `cln_allS2`), and `+coerce-lazy`
  keeps it on the `%done` run's tree (`Comp.kcsP_coerceLazyLS`, the walk of `sure-loop` over a
  predicate of the source and the need, `Ska/RunTotalSrc.lean`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp Lazy

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## `+sure-require-look` keeps `OrdAlloc` -/

section look
variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

theorem oa_split3 {ned : Need} (h : OrdAlloc (needToOrd ned)) :
    OrdAlloc (needToOrd (split3 ned).2.1) ∧ OrdAlloc (needToOrd (split3 ned).2.2) := by
  cases ned with
  | none => exact ⟨trivial, trivial⟩
  | this r => exact ⟨trivial, trivial⟩
  | pair p q => exact ⟨h.1, h.2.1⟩
  | both r p q => exact ⟨h.1, h.2.1⟩

/-- The end of the loop of `+sure-require-look` on a `+cons-need` of two clean needs. -/
theorem oa_wrapN_cons (o : Option Nat) {a b : Need} (ha : OrdAlloc (needToOrd a)) (hb : OrdAlloc (needToOrd b)) :
    OrdAlloc (needToOrd (wrapN o (consNeed a b))) := by
  cases o with
  | none => exact oa_consNeed ha hb
  | some r =>
    unfold consNeed
    split
    · simp only [wrapN, if_true]; trivial
    · rename_i h
      simp only [wrapN, reduceCtorEq, if_false]
      exact ⟨ha, hb, oa_ne h⟩

/-- **The loop of `+sure-require-look` keeps `OrdAlloc`.** -/
theorem oa_lookPath : ∀ (axe : Nat) (ned : Need) (g : Gen Map) (x : Need) (g' : Gen Map),
    OrdAlloc (needToOrd ned) → (lookPath ned axe : CM Map Need) g = some (x, g') → OrdAlloc (needToOrd x) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned g x g' hn h
    unfold lookPath at h
    split at h
    · split at h
      · obtain ⟨r, g1, -, h⟩ := bind_some h
        simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; trivial
      all_goals
        simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact hn
    · rename_i h1
      have hm := ih (mas axe) (mas_lt axe (by omega))
      split at h
      · obtain ⟨y, g1, e1, h⟩ := bind_some h
        simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact oa_wrapN_cons _ (hm _ _ _ _ (oa_split3 hn).1 e1) (oa_split3 hn).2
      · obtain ⟨y, g1, e1, h⟩ := bind_some h
        simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact oa_wrapN_cons _ (oa_split3 hn).1 (hm _ _ _ _ (oa_split3 hn).2 e1)

/-- **`+sure-require-look` keeps `OrdAlloc`** (the need it answers is the sure need with registers
for the looked-at axes it does not reach). -/
theorem oa_sureRequireLook {sur : Sure S} {g g' : Gen Map} {x : Need} (hc : OrdAlloc (needToOrd sur.ned))
    (h : (sureRequireLook sur : CM Map Need) g = some (x, g')) : OrdAlloc (needToOrd x) := by
  unfold sureRequireLook at h
  generalize HoonSet.toList sur.lok = l at h
  have ha : ∀ g x g', (pure sur.ned : CM Map Need) g = some (x, g') → OrdAlloc (needToOrd x) := fun g x g' e => by
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1]; exact hc
  generalize (pure sur.ned : CM Map Need) = acc at h ha
  induction l generalizing acc with
  | nil => exact ha _ _ _ h
  | cons axe rest ih =>
    simp only [List.foldl_cons] at h
    refine ih _ h (fun g1 x1 g1' e => ?_)
    obtain ⟨n, g2, e1, e⟩ := bind_some e
    have hn := ha _ _ _ e1
    split at e
    · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
      rw [← e.1]; exact hn
    · split at e
      · cases e
      · exact oa_lookPath axe n g2 x1 g1' hn e

end look

/-! ## The steps of the soft run keep `SoftAll ReqOA` -/

/-- **Every requirement's need of the entry is in the author's normal form** (the second half of
`Comp.ReqCut`). -/
def ReqOA (c : SoftCall) : Prop := ∀ p ∈ c.req, OrdAlloc (needToOrd p.2)

section steps
variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

local notation "IOA" => SoftAll (Map := Map) ReqOA

/-- `+soft-ask` of a clean need keeps `SoftAll ReqOA`. -/
theorem kcsOA_ask (o src : Nat) {N : Need} (h : OrdAlloc (needToOrd N)) : KCS IOA (softAsk o src N : CMS Map Unit) := by
  constructor
  intro s x s' e hI
  unfold softAsk at e
  split at e
  · cases e; exact hI
  · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    exact softAll_put hI o _ fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · exact hI o c hc p hp

/-- `+soft-new` puts an entry with no `req`. -/
theorem kcsOA_new (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (pro out : Nat)
    (aux : Option (Nat × Noun)) : KCS IOA (softNew o kin b rin ned sur pro out aux : CMS Map Unit) := by
  constructor
  intro s x s' h hI
  unfold softNew at h
  cases h
  exact softAll_put hI o _ fun p hp => by cases hp

/-- `+soft-bond` moves an entry with its `req`. -/
theorem kcsOA_bond (nex : NextL S) (region : List Nat) : KCS IOA (softBond nex region : CMS Map (NextL S)) := by
  unfold softBond
  refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun l => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun o =>
    KCS.bind' (Compiler.kcs_liftS_soft _ _) fun h => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => ?_
  constructor
  intro s x s' e hI
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
  cases e
  refine softAll_put (fun o' c' e' => ?_) o _ (hI _ c hc)
  rw [HoonMap.get_del] at e'
  split at e'
  · cases e'
  · exact hI o' c' e'

/-- `+crash-need` at a clean need. -/
theorem kcsOA_crashNeedS (o : Nat) (atom : Sum Nat Nat) {ned : Need} (h : OrdAlloc (needToOrd ned)) :
    KCS IOA (crashNeedS o atom ned : CMS Map Unit) := by
  cases atom with
  | inr p =>
    unfold crashNeedS
    exact KCS.withSoft' fun _ => KCS.ite' _ (kcsOA_ask _ _ h) (Compiler.kcs_liftS_soft _ _)
  | inl n =>
    unfold crashNeedS
    exact KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.withSoft' fun _ => KCS.ite' _
      (KCS.bind' (KCS.softHead' _) fun _ => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => kcsOA_ask _ _ h)
      (Compiler.kcs_liftS_soft _ _)

/-- The loop of `+mede` at a clean need. -/
theorem kcsOA_medeLoopS (o : Nat) : ∀ (som : Noun) (ned : Need), OrdAlloc (needToOrd ned) →
    KCS IOA (medeLoopS o som ned : CMS Map Unit)
  | _, Need.none, _ => by unfold medeLoopS; exact KCS.pure' _
  | som, Need.this r, _ => by unfold medeLoopS; exact Compiler.kcs_liftS_soft _ _
  | Noun.atom n, Need.pair p q, h => by unfold medeLoopS; exact kcsOA_crashNeedS _ _ h
  | Noun.cell a b, Need.pair p q, h => by
    unfold medeLoopS
    exact KCS.bind' (kcsOA_medeLoopS o a p h.1) fun _ => kcsOA_medeLoopS o b q h.2.1
  | Noun.atom n, Need.both r h t, hc => by unfold medeLoopS; exact kcsOA_crashNeedS _ _ hc
  | Noun.cell a b, Need.both r h t, hc => by
    unfold medeLoopS
    exact KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (kcsOA_medeLoopS o a h hc.1) fun _ =>
      kcsOA_medeLoopS o b t hc.2.1

end steps

/-! ## What `WalkP` asks at every node (track M28: moved here from `CompCovNode.lean`, for the walks
below, which call `kcsN_walkLazyS` of `Ska/SoftWalkNodes.lean`) -/

mutual
/-- What `WalkP` asks at every node, at the root and at every entry. -/
theorem walkP_entries {Q : Sure CSet → Prop} : ∀ (o : Nat) (laz : Lazy CSet), WalkP (fun _ s => Q s) o laz →
    Q laz.sure ∧ ∀ e ∈ entries laz, Q e.2.sure
  | o, Lazy.mk s f b, h => by
    rw [WalkP] at h
    refine ⟨h.1, fun e he => ?_⟩
    rw [entries, List.mem_append] at he
    rcases he with he | he
    · exact walkPB_entries b h.2.2 e he
    · exact walkPF_entries f h.2.1 e he
theorem walkPF_entries {Q : Sure CSet → Prop} : ∀ f : List (Lazy.ForkE CSet), WalkPF (fun _ s => Q s) f →
    ∀ e ∈ forkEntries f, Q e.2.sure
  | [], _, e, he => by simp [forkEntries] at he
  | ((oy, y), (on, n)) :: r, h, e, he => by
    rw [WalkPF] at h
    rw [forkEntries] at he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with ((rfl | he) | (rfl | he)) | he
    · exact (walkP_entries oy y h.1).1
    · exact (walkP_entries oy y h.1).2 e he
    · exact (walkP_entries on n h.2.1).1
    · exact (walkP_entries on n h.2.1).2 e he
    · exact walkPF_entries r h.2.2 e he
theorem walkPB_entries {Q : Sure CSet → Prop} : ∀ b : List (Nat × Lazy CSet), WalkPB (fun _ s => Q s) b →
    ∀ e ∈ bondEntries b, Q e.2.sure
  | [], _, e, he => by simp [bondEntries] at he
  | (ob, l) :: r, h, e, he => by
    rw [WalkPB] at h
    rw [bondEntries] at he
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with (rfl | he) | he
    · exact (walkP_entries ob l h.1).1
    · exact (walkP_entries ob l h.1).2 e he
    · exact walkPB_entries r h.2 e he
end

mutual
/-- A clean lazy need read as `Glue.LzS` (the form `Raw.kcsQ_coerceLazyLS` takes). -/
theorem lzS_of_walkP {Q : Sure CSet → Prop} : ∀ (o : Nat) (l : Lazy CSet), WalkP (fun _ s => Q s) o l → Glue.LzS Q l
  | o, mk s fk bd, h => Glue.LzS.mk h.1 (fun e he => (lzS_of_walkPF fk h.2.1 e he).1)
      (fun e he => (lzS_of_walkPF fk h.2.1 e he).2) (fun e he => lzS_of_walkPB bd h.2.2 e he)

theorem lzS_of_walkPF {Q : Sure CSet → Prop} : ∀ (l : List (ForkE CSet)), WalkPF (fun _ s => Q s) l →
    ∀ e ∈ l, Glue.LzS Q e.1.2 ∧ Glue.LzS Q e.2.2
  | [], _, e, he => absurd he List.not_mem_nil
  | ((oy, y), (on, n)) :: rest, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨lzS_of_walkP oy y h.1, lzS_of_walkP on n h.2.1⟩
    · exact lzS_of_walkPF rest h.2.2 e he

theorem lzS_of_walkPB {Q : Sure CSet → Prop} : ∀ (l : List (Nat × Lazy CSet)), WalkPB (fun _ s => Q s) l →
    ∀ e ∈ l, Glue.LzS Q e.2
  | [], _, e, he => absurd he List.not_mem_nil
  | (o, l) :: rest, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact lzS_of_walkP o l h.1
    · exact lzS_of_walkPB rest h.2 e he
end


section kern

local notation "IOA" => SoftAll (Map := TreapMap mugF) ReqOA

/-- **`+kern` of a clean lazy need keeps `SoftAll ReqOA`**: each `+soft-ask` asks for
`+sure-require-look` of a clean sure need. -/
theorem kcsOA_kernS (o : Nat) {laz : Lazy CSet} (hc : LAll CleanS laz) :
    KCS IOA (kernS o laz : CMS (TreapMap mugF) Nat) := by
  unfold kernS
  refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun r => KCS.bind' KCS.get' fun s =>
    KCS.ite' _ (KCS.pure' _) (KCS.bind' ?_ fun _ => KCS.pure' _)
  refine kcsN_walkLazyS (Q := fun _ s => CleanS s) (fun oL sur hs => ?_) o laz
    (walkP_entries o laz (walkP_of_lall o hc))
  refine kcs_bindR (fun n => OrdAlloc (needToOrd n)) (Compiler.kcs_liftS_soft _ _)
    (fun s a s' e => oa_sureRequireLook hs (lstep e)) fun ned hn => ?_
  exact KCS.ite' _ (KCS.pure' _) (KCS.bind' (KCS.ite' _ (KCS.pure' _) (Compiler.kcs_liftS_soft _ _)) fun _ =>
    KCS.withSoft' fun _ => KCS.ite' _ (kcsOA_ask _ _ hn) (KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ =>
      Compiler.kcs_liftS_soft _ _))

theorem kcsOA_lazyShutS (o : Nat) {laz : Lazy CSet} (hc : LAll CleanS laz) :
    KCS IOA (lazyShutS o laz : CMS (TreapMap mugF) (Lazy CSet)) := by
  unfold lazyShutS
  exact KCS.withSoft' fun _ => KCS.ite' _ (KCS.pure' _) (KCS.bind' (kcsOA_kernS o hc) fun _ => KCS.pure' _)

theorem kcsOA_kerfS {nex : NextL CSet} (hc : LAll CleanS nex.laz) :
    KCS IOA (kerfS nex : CMS (TreapMap mugF) (Nat × Nat)) := by
  unfold kerfS
  exact KCS.bind' (Compiler.kcs_liftS_soft _ _) fun o => KCS.bind' (kcsOA_kernS o hc) fun _ => KCS.pure' _

theorem kcsOA_medeLS (th : Jmp) (som : Noun) {laz : Lazy CSet} (hc : LAll CleanS laz) :
    KCS IOA (medeLS th som laz : CMS (TreapMap mugF) Nat) := by
  unfold medeLS
  refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun o => KCS.bind' KCS.get' fun s =>
    KCS.ite' _ (KCS.pure' _) (KCS.bind' ?_ fun _ => KCS.pure' _)
  refine kcsN_walkLazyS (Q := fun _ s => CleanS s) (fun oL sur hs => ?_) o laz
    (walkP_entries o laz (walkP_of_lall o hc))
  exact kcs_bindR (fun n => OrdAlloc (needToOrd n)) (Compiler.kcs_liftS_soft _ _)
    (fun s a s' e => oa_sureRequireLook hs (lstep e)) fun ned hn => kcsOA_medeLoopS _ _ _ hn

theorem kcsOA_collapseGateS (r o oLaz : Nat) {sur : Sure CSet} (hs : CleanS sur) :
    KCS IOA (collapseGateS r o oLaz sur : CMS (TreapMap mugF) Unit) := by
  unfold collapseGateS
  refine kcs_bindR (fun n => OrdAlloc (needToOrd n)) (Compiler.kcs_liftS_soft _ _)
    (fun s a s' e => oa_sureRequireLook hs (lstep e)) fun ned hn => ?_
  split
  · exact KCS.pure' _
  · exact KCS.ite' _ (KCS.pure' _) (Compiler.kcs_liftS_soft _ _)
  · exact KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => kcsOA_crashNeedS _ _ hn

theorem kcsOA_collapseLazyAtomLS {nex : NextL CSet} (hc : LAll CleanS nex.laz) :
    KCS IOA (collapseLazyAtomLS nex : CMS (TreapMap mugF) (Option (Nat × Nat))) := by
  obtain ⟨⟨s, fk, bd⟩, th⟩ := nex
  unfold collapseLazyAtomLS
  refine KCS.ite' _ KCS.none' (KCS.ite' _ (KCS.pure' _) ?_)
  refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun x => ?_
  obtain ⟨r, there⟩ := x
  refine KCS.bind' KCS.get' fun _ => KCS.ite' _ (KCS.pure' _) (KCS.bind' ?_ fun _ => KCS.pure' _)
  exact kcsN_walkLazyS (Q := fun _ s => CleanS s) (fun oL sur hs => kcsOA_collapseGateS _ _ _ hs) _ _
    ⟨(trivial : OrdAlloc NeedOrd.this), (walkP_entries there _ (walkP_of_lall there hc)).2⟩

end kern

/-! ## The run keeps `SoftAll ReqOA` from a clean goal -/

section run
variable {env : CallEnv} {snd : Nomm → NeedOrd → Bool}

local notation "IOA" => SoftAll (Map := TreapMap mugF) ReqOA

/-- A lifted step with a fact of its answer read off the `CM` step. -/
theorem kcs_liftR {α β : Type} (P : α → Prop) {m : CM (TreapMap mugF) α} {f : α → CMS (TreapMap mugF) β}
    (hP : ∀ g a g', m g = some (a, g') → P a) (hf : ∀ a, P a → KCS IOA (f a)) : KCS IOA (liftS m >>= f) :=
  kcs_bindR P (Compiler.kcs_liftS_soft _ _) (fun s a s' e => hP _ _ _ (lstep e)) hf

/-- Closes `KCS IOA m` for a step made of `KCS`'s combinators, lifted steps, `+soft-new`,
`+soft-bond`, and the runs `hrp`, `hrq`, `hrr` of the parts at a goal that is always clean. -/
syntax "oa_run" : tactic

set_option hygiene false in
macro_rules | `(tactic| oa_run) => `(tactic| repeat' (first
  | exact KCS.pure' _
  | exact KCS.none'
  | exact KCS.get'
  | exact KCS.softHead' _
  | exact Compiler.kcs_liftS_soft _ _
  | exact kcsOA_new _ _ _ _ _ _ _ _ _
  | exact kcsOA_bond _ _
  | exact hrp _ _ (lc_reg _ 0)
  | exact hrp _ _ (lc_bunt 0)
  | exact hrp _ _ trivial
  | exact hrq _ _ (lc_reg _ 0)
  | exact hrq _ _ (lc_bunt 0)
  | exact hrq _ _ trivial
  | exact hrr _ _ (lc_reg _ 0)
  | exact hrr _ _ (lc_bunt 0)
  | exact hrr _ _ trivial
  | refine KCS.bind' ?_ (fun _ => ?_)
  | refine KCS.withSoft' (fun _ => ?_)
  | refine KCS.ite' _ ?_ ?_
  | split
  | dsimp only))

variable {rp rq rr : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
  (hrp : ∀ g r, GCl g → KCS IOA (rp g r)) (hrq : ∀ g r, GCl g → KCS IOA (rq g r))
  (hrr : ∀ g r, GCl g → KCS IOA (rr g r))
  (crq : ∀ g r s nex s', GCl g → rq g r s = some (nex, s') → LAll CleanS nex.laz)
  (crr : ∀ g r s nex s', GCl g → rr g r s = some (nex, s') → LAll CleanS nex.laz)

include hrp hrq hrr crq crr in
theorem kcsOA_sixNextForkCS (cod : Bell → Option Bool) (p : Nomm) {laz : Lazy CSet} (th : Jmp) (region : List Nat)
    (hc : LAll CleanS laz) : KCS IOA (sixNextForkCS cod rp rq rr p laz th region) := by
  unfold sixNextForkCS
  refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun rc => ?_
  refine kcs_liftR (fun x => LAll CleanS x.1.laz ∧ LAll CleanS x.2.laz)
    (fun g x g' e => lc_forkL (nex := ⟨laz, th⟩) hc e) fun x hx => ?_
  obtain ⟨g0, g1⟩ := x
  refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun rid => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun cb => ?_
  refine kcs_bindR (fun n => LAll CleanS n.laz) (hrr _ _ hx.2) (fun s n s' e => crr (CGoalL.next _ _) _ _ _ _ hx.2 e) fun n1 d1 => ?_
  refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun cw => ?_
  refine kcs_bindR (fun n => LAll CleanS n.laz) (hrq _ _ hx.1) (fun s n s' e => crq (CGoalL.next _ _) _ _ _ _ hx.1 e) fun n0 d0 => ?_
  refine kcs_liftR (fun x => LAll CleanS x.1) (fun g x g' e => lc_sect d0 d1 e) fun x cl => ?_
  obtain ⟨lz, yes, nuh⟩ := x
  refine kcs_liftR (fun l => LAll CleanS l) (fun g x g' e => lc_liftPastFork cl e) fun lz2 cl2 => ?_
  refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun o => KCS.bind' (kcsOA_lazyShutS o cl2) fun _ => ?_
  exact KCS.bind' (hrp _ _ (lc_reg _ 0)) fun _ => Compiler.kcs_liftS_soft _ _

include hrp hrq hrr crq crr in
theorem kcsOA_sixNextSimpleCS (cod : Bell → Option Bool) (p : Nomm) {laz : Lazy CSet} (th : Jmp) (region : List Nat)
    (hc : LAll CleanS laz) : KCS IOA (sixNextSimpleCS cod rp rq rr p laz th region) := by
  have hs : CleanS laz.sure := by obtain ⟨s, f, b⟩ := laz; exact hc.1
  unfold sixNextSimpleCS
  refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun o0 => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun o1 => ?_
  refine kcs_liftR (fun x => LAll CleanS (ofSure x.1) ∧ LAll CleanS (ofSure x.2))
    (fun g x g' e => cs_forkSure' hs e) fun x hx => ?_
  obtain ⟨s0, s1⟩ := x
  dsimp only at hx
  refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun rid => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun cb => ?_
  refine kcs_bindR (fun n => LAll CleanS n.laz) (hrr _ _ hx.2) (fun s n s' e => crr _ _ _ _ _ (show GCl (CGoalL.next (ofSure s1) (jmp0 o1)) from hx.2) e) fun n1 d1 => ?_
  refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun cw => ?_
  refine kcs_bindR (fun n => LAll CleanS n.laz) (hrq _ _ hx.1) (fun s n s' e => crq _ _ _ _ _ (show GCl (CGoalL.next (ofSure s0) (jmp0 o0)) from hx.1) e) fun n0 d0 => ?_
  refine kcs_liftR (fun x => LAll CleanS x.1) (fun g x g' e => lc_sect d0 d1 e) fun x cl => ?_
  obtain ⟨lz, yes, nuh⟩ := x
  refine kcs_liftR (fun l => LAll CleanS l) (fun g x g' e => lc_liftPastFork cl e) fun lz2 cl2 => ?_
  refine KCS.bind' (hrp _ _ trivial) fun _ => KCS.withSoft' fun _ => KCS.ite' _ (Compiler.kcs_liftS_soft _ _) ?_
  exact KCS.bind' (Compiler.kcs_liftS_soft _ _) fun o => KCS.bind' (kcsOA_lazyShutS o cl2) fun _ =>
    Compiler.kcs_liftS_soft _ _

include hrp hrq hrr crq crr in
theorem kcsOA_sixNextLCS (cod : Bell → Option Bool) (p q r : Nomm) :
    ∀ (fuel : Nat) (laz : Lazy CSet) (th : Jmp) (region : List Nat), LAll CleanS laz →
      KCS IOA (sixNextLCS cod snd rp rq rr p q r fuel laz th region)
  | 0, _, _, _, _ => by unfold sixNextLCS; exact KCS.none'
  | fuel + 1, laz, th, region, hc => by
    unfold sixNextLCS
    cases hl : leap laz q r with
    | none => exact KCS.none'
    | some x =>
      cases x with
      | some y =>
        obtain ⟨rest, bys⟩ := y
        exact KCS.bind' (kcsOA_sixNextLCS cod p q r fuel rest th region (lc_leap hc hl).1) fun _ =>
          Compiler.kcs_liftS_soft _ _
      | none =>
        refine KCS.ite' _ (KCS.withSoft' fun _ => KCS.ite' _ ?_ ?_) ?_
        · exact KCS.bind' (kcsOA_kerfS (nex := ⟨laz, th⟩) hc) fun _ =>
            kcsOA_sixNextLCS cod p q r fuel _ _ region (lc_reg _ 0)
        · exact kcsOA_sixNextForkCS hrp hrq hrr crq crr cod p th region hc
        · exact kcsOA_sixNextSimpleCS hrp hrq hrr crq crr cod p th region hc

include hrp hrq in
theorem kcsOA_keyBlockS (b : Bell) (k : Noun) (subV : List Nat) {goal : CGoalL CSet} (hg : GCl goal) :
    KCS IOA (keyBlockS b k subV goal : CMS (TreapMap mugF) Nat) := by
  unfold keyBlockS
  exact kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_simpleNext (gcl_next hg) e) fun nex hn =>
    KCS.bind' (kcsOA_kerfS hn) fun _ => Compiler.kcs_liftS_soft _ _

/-- The argument of a direct call: `+soft-bond` of a clean need, or the need. -/
theorem kcsOA_arg {subNed : Need} (hs : OrdAlloc (needToOrd subNed)) (cb : Nat) (region : List Nat) :
    KCS IOA (withSoft fun sf => if sf cb then softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ : NextL CSet) region
      else pure ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩) ∧
    ∀ s n s', (withSoft fun sf => if sf cb then softBond (⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ : NextL CSet) region
      else pure ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩ : CMS (TreapMap mugF) (NextL CSet)) s = some (n, s') →
      LAll CleanS n.laz :=
  ⟨KCS.withSoft' fun _ => KCS.ite' _ (kcsOA_bond _ _) (KCS.pure' _), fun s n s' e => by
    simp only [withSoft] at e
    exact clnS_arg (nex0 := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 cb⟩) (lc_ofSure hs 0) e⟩

include hrp hrq in
theorem kcsOA_callLS (p q : Nomm) (info : Option (Bell × Option Noun)) (sup : Option Nomm) {goal : CGoalL CSet}
    (region : List Nat) (hg : GCl goal) : KCS IOA (callLS env rp rq p q info sup goal region) := by
  unfold callLS
  rcases info with _ | ⟨b, key⟩
  · refine kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_simpleNext (gcl_next hg) e) fun nex hn => ?_
    refine KCS.bind' (kcsOA_kerfS hn) fun _ => ?_
    oa_run
  · dsimp only
    split
    · oa_run
    · split
      · refine kcs_liftR (fun n => OrdAlloc (needToOrd n)) (fun g x g' e => needOrdAllocRegs_oa _ _ _ _ e)
          fun subNed hs => ?_
        refine KCS.bind' ?_ fun cb => ?_
        · split
          · oa_run
          · exact kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_simpleNext (gcl_next hg) e)
              fun nex hn => KCS.bind' (kcsOA_kerfS hn) fun _ => by oa_run
        · refine kcs_bindR (fun n => LAll CleanS n.laz) (kcsOA_arg hs cb region).1 (kcsOA_arg hs cb region).2
            fun na ha => ?_
          exact KCS.bind' (KCS.ite' _ (KCS.pure' _) (hrq _ _ (lc_bunt 0))) fun _ =>
            KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (hrp _ _ ha) fun _ => Compiler.kcs_liftS_soft _ _
      · split
        · refine kcs_liftR (fun n => OrdAlloc (needToOrd n)) (fun g x g' e => needOrdAllocRegs_oa _ _ _ _ e)
            fun subNed hs => ?_
          refine KCS.bind' (kcsOA_keyBlockS hrp hrq b _ _ hg) fun cb => ?_
          refine kcs_bindR (fun n => LAll CleanS n.laz) (kcsOA_arg hs cb region).1 (kcsOA_arg hs cb region).2
            fun na ha => ?_
          exact KCS.bind' (KCS.ite' _ (KCS.pure' _) (hrq _ _ (lc_bunt 0))) fun _ =>
            KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (hrp _ _ ha) fun _ => Compiler.kcs_liftS_soft _ _
        · exact KCS.none'
      · exact KCS.none'

end run

/-- **Every run of the soft `+run` from a clean goal keeps `SoftAll ReqOA`** (track W23): the
needs it asks for are clean (`kcsOA_kernS`, `kcsOA_medeLS`, `kcsOA_collapseLazyAtomLS` at the
goal, its `+simple-next` and `%6`'s fork lazy, clean by `cln_allS2` and the arms). -/
theorem kcsOA_runLCS2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm) (goal : CGoalL CSet) (region : List Nat), GCl goal →
      KCS (SoftAll (Map := TreapMap mugF) ReqOA) (runLCS2 env snd sup nm goal region) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup goal region hg; simp only [runLCS2]
    have hrp : ∀ g r, GCl g → KCS (SoftAll ReqOA) (runLCS2 env snd sup p g r) := fun g r h => ihp _ _ _ h
    have hrq : ∀ g r, GCl g → KCS (SoftAll ReqOA) (runLCS2 env snd sup q g r) := fun g r h => ihq _ _ _ h
    generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p) = rp at hrp ⊢
    generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup q) = rq at hrq ⊢
    refine kcs_bindR GCl ?_ (fun s g' s' e => ?_) fun goal' hg' => ?_
    · split
      · exact KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.pure' _
      · exact KCS.pure' _
    · cases goal with
      | done =>
        obtain ⟨r, s5, h5, e⟩ := st_bind e
        obtain ⟨o, s6, h6, e⟩ := st_bind e
        simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
        rw [← e.1]; exact lc_reg _ 0
      | pick z o =>
        simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
        rw [← e.1]; trivial
      | next laz th =>
        simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
        rw [← e.1]; exact hg
    · cases goal' with
      | pick z o =>
        exact KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (hrq _ _ (lc_bunt 0)) fun _ =>
          KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (hrp _ _ (lc_bunt 0)) fun _ =>
          Compiler.kcs_liftS_soft _ _
      | done => exact KCS.none'
      | next laz th =>
        refine kcs_liftR (fun x => LAll CleanS x.1 ∧ LAll CleanS x.2.1)
          (fun g x g' e => lc_splitL (nex := ⟨laz, th⟩) hg' e) fun x hx => ?_
        obtain ⟨hed, tel, o⟩ := x
        refine kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_past (nex := ⟨hed, jmp0 o⟩) hx.1 e)
          fun nexh cH => ?_
        exact KCS.bind' (hrq _ _ hx.2) fun _ => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ =>
          KCS.bind' (hrp _ _ cH) fun _ => Compiler.kcs_liftS_soft _ _
  | n0 _ => intro sup goal region hg; simp only [runLCS2]; exact Compiler.kcs_liftS_soft _ _
  | n1 k =>
    intro sup goal region hg
    cases goal with
    | next laz th => simp only [runLCS2]; exact KCS.bind' (kcsOA_medeLS th k hg) fun _ => KCS.pure' _
    | pick z o => simp only [runLCS2]; exact Compiler.kcs_liftS_soft _ _
    | done => simp only [runLCS2]; exact Compiler.kcs_liftS_soft _ _
  | n2 p q info ihp ihq =>
    intro sup goal region hg; simp only [runLCS2]
    exact kcsOA_callLS (fun g r h => ihp _ _ _ h) (fun g r h => ihq _ _ _ h) p q info sup region hg
  | n3 p ihp =>
    intro sup goal region hg
    have hrp : ∀ g r, GCl g → KCS (SoftAll ReqOA) (runLCS2 env snd sup p g r) := fun g r h => ihp _ _ _ h
    cases goal with
    | next laz th =>
      simp only [runLCS2]
      refine KCS.ite' _ (hrp _ _ hg) (KCS.bind' (kcsOA_collapseLazyAtomLS (nex := ⟨laz, th⟩) hg) fun a => ?_)
      generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p) = rp at hrp ⊢
      have hrq := hrp; have hrr := hrp
      oa_run
    | pick z o =>
      simp only [runLCS2]
      generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p) = rp at hrp ⊢
      have hrq := hrp; have hrr := hrp
      oa_run
    | done =>
      simp only [runLCS2]
      generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p) = rp at hrp ⊢
      have hrq := hrp; have hrr := hrp
      oa_run
  | n4 p ihp =>
    intro sup goal region hg
    have hrp : ∀ g r, GCl g → KCS (SoftAll ReqOA) (runLCS2 env snd sup p g r) := fun g r h => ihp _ _ _ h
    cases goal with
    | next laz th =>
      simp only [runLCS2]
      refine KCS.bind' (kcsOA_collapseLazyAtomLS (nex := ⟨laz, th⟩) hg) fun a => ?_
      generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p) = rp at hrp ⊢
      have hrq := hrp; have hrr := hrp
      oa_run
    | pick z o =>
      simp only [runLCS2]
      generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p) = rp at hrp ⊢
      have hrq := hrp; have hrr := hrp
      oa_run
    | done =>
      simp only [runLCS2]
      generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p) = rp at hrp ⊢
      have hrq := hrp; have hrr := hrp
      oa_run
  | n5 p q ihp ihq =>
    intro sup goal region hg
    have hrp : ∀ g r, GCl g → KCS (SoftAll ReqOA) (runLCS2 env snd sup p g r) := fun g r h => ihp _ _ _ h
    have hrq : ∀ g r, GCl g → KCS (SoftAll ReqOA) (runLCS2 env snd sup q g r) := fun g r h => ihq _ _ _ h
    have hrr := hrp
    cases goal with
    | next laz th =>
      simp only [runLCS2]
      refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ =>
        KCS.bind' (KCS.bind' (kcsOA_collapseLazyAtomLS (nex := ⟨laz, th⟩) hg) fun a => ?_) fun _ => ?_
      · oa_run
      · generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p) = rp at hrp hrr ⊢
        generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup q) = rq at hrq ⊢
        oa_run
    | pick z o =>
      simp only [runLCS2]
      generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p) = rp at hrp hrr ⊢
      generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup q) = rq at hrq ⊢
      oa_run
    | done =>
      simp only [runLCS2]
      generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p) = rp at hrp hrr ⊢
      generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup q) = rq at hrq ⊢
      oa_run
  | n6 p q r ihp ihq ihr =>
    intro sup goal region hg
    have hrp : ∀ g r', GCl g → KCS (SoftAll ReqOA) (runLCS2 env snd sup p g r') := fun g r' h => ihp _ _ _ h
    have hrq : ∀ g r', GCl g → KCS (SoftAll ReqOA) (runLCS2 env snd sup q g r') := fun g r' h => ihq _ _ _ h
    have hrr : ∀ g r', GCl g → KCS (SoftAll ReqOA) (runLCS2 env snd sup r g r') := fun g r' h => ihr _ _ _ h
    have crq : ∀ g r' s nex s', GCl g → runLCS2 env snd sup q g r' s = some (nex, s') → LAll CleanS nex.laz :=
      fun g r' s nex s' h e => cln_allS2 env snd q sup g r' s s' nex e h
    have crr : ∀ g r' s nex s', GCl g → runLCS2 env snd sup r g r' s = some (nex, s') → LAll CleanS nex.laz :=
      fun g r' s nex s' h e => cln_allS2 env snd r sup g r' s s' nex e h
    cases goal with
    | next laz th =>
      simp only [runLCS2]
      exact kcsOA_sixNextLCS hrp hrq hrr crq crr _ _ _ _ 3 laz th region hg
    | _ =>
      simp only [runLCS2]
      refine kcs_bindR (fun n => LAll CleanS n.laz) (hrr _ _ hg) (fun s n s' e => crr _ _ _ _ _ hg e) fun n1 c1 => ?_
      refine kcs_bindR (fun n => LAll CleanS n.laz) (hrq _ _ hg) (fun s n s' e => crq _ _ _ _ _ hg e) fun n0 c0 => ?_
      refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun yes => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun nuh =>
        KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ =>
        KCS.ite' _ KCS.none' (KCS.ite' _ KCS.none' ?_)
      refine kcs_liftR (fun l => LAll CleanS l) (fun g x g' e => lc_liftPastFork
        (lz := mk Sure.bunt [((yes, n0.laz), (nuh, n1.laz))] [])
        ⟨trivial, ⟨walkP_of_lall _ c0, walkP_of_lall _ c1, trivial⟩, trivial⟩ e) fun lz cl => ?_
      exact KCS.bind' (hrp _ _ trivial) fun _ => KCS.withSoft' fun _ => KCS.ite' _ (Compiler.kcs_liftS_soft _ _)
        (KCS.bind' (Compiler.kcs_liftS_soft _ _) fun o => KCS.bind' (kcsOA_lazyShutS o cl) fun _ =>
          Compiler.kcs_liftS_soft _ _)
  | n7 p q ihp ihq =>
    intro sup goal region hg; simp only [runLCS2]
    exact kcs_bindR (fun n => LAll CleanS n.laz) (ihq _ _ _ hg)
      (fun s n s' e => cln_allS2 env snd q (some p) goal region s s' n e hg) fun nex hn => ihp _ _ _ hn
  | n10 a v q ihv ihq =>
    intro sup goal region hg; simp only [runLCS2]
    refine kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_simpleNext (gcl_next hg) e) fun nx hn => ?_
    refine kcs_liftR (fun x => LAll CleanS x.1 ∧ LAll CleanS x.2.1) (fun g x g' e => lc_intoL hn e) fun x hx => ?_
    obtain ⟨don, rec, o⟩ := x
    refine kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_past (nex := ⟨rec, jmp0 o⟩) hx.2 e)
      fun nexR cR => ?_
    exact KCS.bind' (ihv _ _ _ hx.1) fun _ => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ =>
      KCS.bind' (ihq _ _ _ cR) fun _ => Compiler.kcs_liftS_soft _ _
  | n11s tag q body ihq =>
    intro sup goal region hg; simp only [runLCS2]
    refine KCS.ite' _ (ihq _ _ _ hg) ?_
    refine kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_simpleNext (gcl_next hg) e) fun nx hn => ?_
    refine kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_pastIf hn e) fun nx2 hn2 => ?_
    exact KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (ihq _ _ _ hn2) fun _ =>
      KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.pure' _
  | n11d tag h q body ihh ihq =>
    intro sup goal region hg; simp only [runLCS2]
    refine KCS.ite' _ ?_ ?_
    · exact KCS.bind' (ihq _ _ _ hg) fun _ => KCS.ite' _ (KCS.pure' _) (KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ =>
        KCS.bind' (ihh _ _ _ (lc_bunt 0)) fun _ => Compiler.kcs_liftS_soft _ _)
    · refine kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_simpleNext (gcl_next hg) e) fun nx hn => ?_
      refine kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_pastIf hn e) fun nx2 hn2 => ?_
      exact KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ =>
        KCS.bind' (ihq _ _ _ hn2) fun _ => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ =>
        KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (ihh _ _ _ (lc_reg _ 0)) fun _ =>
        Compiler.kcs_liftS_soft _ _
  | mean p b q body k ihp ihq =>
    intro sup goal region hg; simp only [runLCS2]
    split
    · exact KCS.none'
    · refine kcs_liftR (fun n => OrdAlloc (needToOrd n)) (fun g x g' e => needOrdAllocRegs_oa _ _ _ _ e)
        fun subNed hs => ?_
      refine kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_simpleNext (gcl_next hg) e) fun nx hn => ?_
      refine kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_pastIf hn e) fun nx2 hn2 => ?_
      refine KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (ihq _ _ _ hn2) fun _ =>
        KCS.bind' (Compiler.kcs_liftS_soft _ _) fun _ => KCS.bind' (Compiler.kcs_liftS_soft _ _) fun prol => ?_
      refine kcs_bindR (fun n => LAll CleanS n.laz) (KCS.ite' _ (KCS.pure' _)
        (KCS.bind' (kcsOA_new _ _ _ _ _ _ _ _ _) fun _ => kcsOA_bond _ _)) (fun s n s' e => ?_) fun na ha => ?_
      · split at e
        · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
          rw [← e.1]; exact lc_ofSure hs 0
        · obtain ⟨_, s9, _, e⟩ := st_bind e
          exact clnS_softBond (lc_ofSure hs 0) e
      · exact KCS.bind' (ihp _ _ _ ha) fun _ => Compiler.kcs_liftS_soft _ _
  | n12 p q ihp ihq =>
    intro sup goal region hg; simp only [runLCS2]
    refine kcs_liftR (fun n => LAll CleanS n.laz) (fun g x g' e => lc_simpleNext (gcl_next hg) e) fun nx hn => ?_
    refine KCS.bind' (kcsOA_kerfS hn) fun _ => ?_
    have hrp : ∀ g r, GCl g → KCS (SoftAll ReqOA) (runLCS2 env snd sup p g r) := fun g r h => ihp _ _ _ h
    have hrq : ∀ g r, GCl g → KCS (SoftAll ReqOA) (runLCS2 env snd sup q g r) := fun g r h => ihq _ _ _ h
    have hrr := hrp
    generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p) = rp at hrp hrr ⊢
    generalize (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup q) = rq at hrq ⊢
    oa_run

/-! ## Where `+soft-done` starts -/

/-- **The needs of `req` are in the author's normal form where `+soft-done` starts** (track W23):
the `%done` run keeps it from the empty soft map (`kcsOA_runLCS2`), `+need-ord-alloc-regs` is a
lifted step (the soft map is passed on), and `+coerce-lazy` keeps it on the run's clean tree
(`Comp.kcsP_coerceLazyLS` at `A := True`, `T := OrdAlloc`). -/
theorem reqOA_fin {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Cape}
    {nex : NextL CSet} {g1 g3 : GenSf (TreapMap mugF)} {nedF : Need} {g2 : Comp.Gen (TreapMap mugF)} {u : Unit}
    (h1 : runLCS2 env snd Option.none nm (CGoalL.done : CGoalL CSet) [] (GenSf.ofGen gen0) = some (nex, g1))
    (h3 : coerceLazyLS nedF less nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf (TreapMap mugF)) = some (u, g3)) :
    ∀ k s, HoonMap.get g3.soft k = some s → ReqOA s := by
  have A : SoftAll ReqOA g1 := (kcsOA_runLCS2 env snd nm Option.none CGoalL.done [] trivial).keep _ _ _ h1
    (softAll_ofGen _ _)
  have hc : LAll CleanS nex.laz := cln_allS2 env snd nm Option.none CGoalL.done [] _ _ nex h1 trivial
  have K := kcsP_coerceLazyLS (I := SoftAll (Map := TreapMap mugF) ReqOA) (A := fun _ => True)
    (T := fun N => OrdAlloc (needToOrd N)) nex.th.there (fun _ {_} m _ _ => Compiler.kcs_liftS_soft _ m)
    (fun o src N _ hN => kcsOA_ask o src hN)
    (fun N hN a b e => by
      rcases e with rfl | ⟨r, rfl⟩
      · exact ⟨hN.1, hN.2.1⟩
      · exact ⟨hN.1, hN.2.1⟩)
    (fun N a hN hne => (oa_fromPath hN hne a).1) (ned := nedF) less (fun _ _ => trivial) (Q := CleanS)
    (fun s lok g tgt g' hs e => oa_sureRequireLook (sur := (⟨s.ned, lok⟩ : Sure CSet)) hs e) nex.laz
    (lzS_of_walkP 0 nex.laz (walkP_of_lall 0 hc))
  exact K.keep _ u g3 h3 A

#check @oa_lookPath
#check @oa_sureRequireLook
#check @kcsOA_ask
#check @kcsOA_kernS
#check @kcsOA_medeLS
#check @kcsOA_collapseLazyAtomLS
#check @oa_split3
#check @oa_wrapN_cons
#check @kcsOA_new
#check @kcsOA_bond
#check @kcsOA_crashNeedS
#check @kcsOA_medeLoopS
#check @kcsOA_lazyShutS
#check @kcsOA_kerfS
#check @kcsOA_collapseGateS
#check @lzS_of_walkP
#check @kcs_liftR
#check @kcsOA_sixNextForkCS
#check @kcsOA_sixNextSimpleCS
#check @kcsOA_sixNextLCS
#check @kcsOA_keyBlockS
#check @kcsOA_arg
#check @kcsOA_callLS
#check @kcsOA_runLCS2
#check @reqOA_fin
#print axioms reqOA_fin

end Compiler
end Formalization
