import lemmas.Ska.DownParVRunSoft
import lemmas.Ska.DownParVRunFork
import lemmas.Ska.SoftWalkNodes

/-!
# The soft asks of the goal-stack run at `DI` (track C9g)

`kuStepsGS_of`'s four asking fields at `DI` (`hkerf`, `hlazyShut`, `hmede`, `hcollapse`), each an instance
of the one walk lemma `kcsN_walkLazyS` (`Ska/SoftWalkNodes.lean`).

* `DI.quiet`: a quiet step (no label made, the ends kept, `re` grows) keeps `DI`.
* **`di_ask`**: `+soft-ask` at `o` keeps `DI` when the entry's head is below `bo` and each asked register
  is below `re` and is a register of the stack's trees at `o` (the head reaches `o`: `DI.key`), or at
  least a bound of every jump's arguments (no jump passes it: `DownParV.of_lt`), or `o` is reached by
  no jump (`AskV`).
* `DIW Gs R0 R2 g0`: the walk's invariant, `DI` at the stack the walk started at, quiet since `g0`.
* The gates: `kcsDIW_kernGate` (`+kern`), `kcsDIW_collapseGate` (`+collapse-lazy-atom`), `kcsDIW_medeGate`
  (`+mede`, its loop `kcsDIW_medeLoopS`); each starts with `+sure-require-look` (`kcsDIW_look`: the
  target's registers are the node's or fresh).
* **`di_kernS`**, **`di_kerf`** (`hkerf`), **`di_lazyShut`** (`hlazyShut`), **`di_mede`** (`hmede`),
  **`di_collapse`** (`hcollapse`).  `hkerf` and `hcollapse` need the labels of the top's tree below `bo`
  (`LL`), `hlazyShut` the rider's label to be a target of the goal: the calculus fields carry them.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

theorem bindS_apply {α β : Type} (x : CMS Map α) (f : α → CMS Map β) (s : GenSf Map) :
    (x >>= f) s = (x s).bind fun p => f p.1 p.2 := rfl

theorem getS_apply (s : GenSf Map) : (get : CMS Map (GenSf Map)) s = some (s, s) := rfl

theorem pureS_apply {α : Type} (a : α) (s : GenSf Map) : (pure a : CMS Map α) s = some (a, s) := rfl

/-! ## One ask, one quiet step -/

/-- A label with no block reaches only itself. -/
theorem rfrom_none {bl : Map Blob} {x z : Nat} (h : RFrom bl x z) (hx : HoonMap.get bl x = Option.none) : x = z := by
  cases h with
  | refl => rfl
  | step hb _ _ => rw [hx] at hb; cases hb

/-- **The head of a soft entry keyed below `bo` is below `bo`**: it reaches the key, and a label from
`bo` on has no block, so it reaches only itself. -/
theorem DI.headLt {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {o : Nat} {c : SoftCall} (D : DI Gs s)
    (hc : HoonMap.get s.soft o = some c) (ho : o < s.g.bo) : c.head < s.g.bo :=
  Nat.lt_of_not_le fun hle => by
    have := rfrom_none (D.key o c hc) (D.rg.none hle)
    omega

/-- **A target of a stack element's goal is below `bo`** (`JFit` of its jumps). -/
theorem DI.tgtLt {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : DI Gs s) {e : GEl S Γ} (he : e ∈ Gs) {o : Nat}
    (ho : o ∈ gTgts e.1) : o < s.g.bo := by
  rcases e with ⟨G, R, γ⟩
  cases G with
  | next laz th =>
    simp only [gTgts, List.mem_singleton] at ho; subst ho
    exact (D.fit _ he laz th rfl).2.1
  | pick y n =>
    simp only [gTgts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho
    obtain ⟨fy, fn⟩ := (D.el _ he).1 y n rfl
    rcases ho with rfl | rfl
    · exact fy.2.1
    · exact fn.2.1
  | done => simp [gTgts] at ho

/-- **A quiet step keeps `DI`** (no label made, every block keeps its parameters and end; `re` grows). -/
theorem DI.quiet {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {g' : Comp.Gen Map} (D : DI Gs s)
    (q : Quiet s.g g') (hre : s.g.re ≤ g'.re) : DI Gs ⟨g', s.soft⟩ := by
  have hl := D.rg.lab
  have hs : ∀ x, SameAt x s.g.blocks g'.blocks := sameAt_of_quiet q hl
  have hbo : s.g.bo ≤ g'.bo := Nat.le_of_eq q.2.symm
  exact {
    dpv := downParV_quiet D.dpv q hl fun _ _ h => h
    rg := (rg_quiet (T := fun _ => True) D.rg q).1
    ab := ab_of_le (allB_quiet D.ab q) hre
    arg := fun k b j r hb hjm hr => by
      obtain ⟨b0, hb0, -, hf⟩ := sameAt_back (hs k) hb
      rw [hf] at hjm
      exact Nat.lt_of_lt_of_le (D.arg k b0 j r hb0 hjm hr) hre
    vlt := fun z q' hq => Nat.lt_of_lt_of_le (D.vlt z q' hq) hre
    vbo := fun z q' hz => D.vbo z q' (Nat.le_trans hbo hz)
    fit := fun el hel laz th hg => jfit_sameAt (D.fit el hel laz th hg) hbo fun x _ => hs x
    key := D.key.pres (rpres_sameAt fun k _ _ => hs k)
    el := fun e he => (D.el e he).fit fun _ h => jfit_sameAt h hbo fun x _ => hs x }

/-- A label reached after a quiet step was reached before. -/
theorem reached_quiet {g g' : Comp.Gen Map} (q : Quiet g g') (hl : LabLt g) {z : Nat} (h : Reached g'.blocks z) :
    Reached g.blocks z := by
  obtain ⟨y, b, j, hb, hj, hr⟩ := h
  have hs := sameAt_of_quiet q hl
  obtain ⟨b0, hb0, -, hf⟩ := sameAt_back (hs y) hb
  exact ⟨y, b0, j, hb0, by rw [← hf]; exact hj, (rfrom_sameAt (fun _ _ j' _ _ => hs j'.there) _ _ hr (hs _)).1⟩

/-- `ArgLt` across a quiet step (track C9h: named `ArgLt.quiet`, as `argLt_quiet` of `Ska/SoftDonePreOf.lean`
is that file's, at `re`; no `LabLt` needed, by `allB_quiet`). -/
theorem ArgLt.quiet {g g' : Comp.Gen Map} {R : Nat} (h : ArgLt g.blocks R) (q : Quiet g g') :
    ArgLt g'.blocks R := fun k b j r hb hj hr =>
  allB_quiet (PB := fun _ f => ∀ j ∈ getJmps f, ∀ r, some r ∈ j.args → r < R)
    (fun k b hb j hj r hr => h k b j r hb hj hr) q k b hb j hj r hr

/-- The virtual parameters of the soft map after `+soft-ask` at `o`: the old ones, and the asked need's
at the entry's head. -/
theorem softV_ask {sf : Map SoftCall} {o src : Nat} {ned : Need} {c : SoftCall} (hc : HoonMap.get sf o = some c)
    {z q : Nat} (h : q ∈ softV (HoonMap.put sf o { c with req := (src, ned) :: c.req }) z) :
    q ∈ softV sf z ∨ (c.head = z ∧ NMem ned q) := by
  obtain ⟨k, c', hk, hz, p, hp, hq⟩ := softV_mem.mp h
  simp only [HoonMap.get_put] at hk
  split at hk
  · cases hk
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr ⟨hz, (mem_flatten _ _).mp hq⟩
    · exact Or.inl (softV_mem.mpr ⟨o, c, hc, hz, p, hp, hq⟩)
  · exact Or.inl (softV_mem.mpr ⟨k, c', hk, hz, p, hp, hq⟩)

/-- **What an ask at `o` may put** (track C9g): a register of the stack's trees at `o`, one at least `R0`
(no jump passes it), or anything when no jump reaches `o`. -/
def AskV {Γ : Type} (Gs : List (GEl S Γ)) (R0 : Nat) (bl : Map Blob) (o p : Nat) : Prop :=
  p ∈ elsV Gs o ∨ R0 ≤ p ∨ ¬ Reached bl o

/-- **`+soft-ask` keeps `DI`** (track C9g): the entry's head below `bo`, every asked register below `re`
and meeting `AskV` at `o`; no jump passes a register from `R0` on. -/
theorem di_ask {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {o src : Nat} {ned : Need} {c : SoftCall} {R0 : Nat}
    (D : DI Gs s) (hc : HoonMap.get s.soft o = some c) (hh : c.head < s.g.bo) (hA : ArgLt s.g.blocks R0)
    (hn : ∀ p, NMem ned p → p < s.g.re ∧ AskV Gs R0 s.g.blocks o p) :
    DI Gs ⟨s.g, HoonMap.put s.soft o { c with req := (src, ned) :: c.req }⟩ where
  dpv := DownParV.of_lt hA (D.dpv.up fun z q hz hq => by
    obtain ⟨hq, hlt⟩ := List.mem_filter.mp hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases softV_ask hc hq with hq | ⟨rfl, hm⟩
      · exact ⟨_, RFrom.refl _, List.mem_append_left _ hq⟩
      · rcases (hn q hm).2 with hv | h0 | hnr
        · exact ⟨o, D.key o c hc, List.mem_append_right _ hv⟩
        · exact absurd (of_decide_eq_true hlt) (Nat.not_lt.mpr h0)
        · obtain ⟨y, b, j, hb, hj, hr⟩ := hz
          exact absurd ⟨y, b, j, hb, hj, hr.trans (D.key o c hc)⟩ hnr
    · exact ⟨z, RFrom.refl _, List.mem_append_right _ hq⟩)
  rg := D.rg
  ab := D.ab
  arg := D.arg
  vlt z q hq := by
    rcases hq with hq | hq
    · rcases softV_ask hc hq with hq | ⟨-, hm⟩
      · exact D.vlt z q (Or.inl hq)
      · exact (hn q hm).1
    · exact D.vlt z q (Or.inr hq)
  vbo z q hz := ⟨fun hq => by
      rcases softV_ask hc hq with hq | ⟨rfl, -⟩
      · exact (D.vbo _ q hz).1 hq
      · exact absurd hz (Nat.not_le.mpr hh),
    (D.vbo z q hz).2⟩
  fit := D.fit
  key k c' hk := by
    simp only [HoonMap.get_put] at hk
    split at hk
    · cases hk
      rename_i e
      have e' : o = k := by first | exact e | exact e.symm
      subst e'
      exact D.key o c hc
    · exact D.key k c' hk
  el := D.el

/-! ## The walk's invariant and its steps -/

/-- **The walk's invariant at `DI`** (track C9g): `DI` at the stack `Gs` the walk started at, the `Gen`
part quiet since the start `g0` (no label made, the ends kept), `re` at least `R2`, no jump passing a
register from `R0` on, every label of `g0` below its `bo`. -/
def DIW {Γ : Type} (Gs : List (GEl S Γ)) (R0 R2 : Nat) (g0 : Comp.Gen Map) (s : GenSf Map) : Prop :=
  DI Gs s ∧ Quiet g0 s.g ∧ R2 ≤ s.g.re ∧ ArgLt s.g.blocks R0 ∧ LabLt g0

section W
variable {Γ : Type} {Gs : List (GEl S Γ)} {R0 R2 : Nat} {g0 : Comp.Gen Map}

theorem DIW.step {s : GenSf Map} {g' : Comp.Gen Map} (h : DIW Gs R0 R2 g0 s) (q : Quiet s.g g') (hre : s.g.re ≤ g'.re) :
    DIW Gs R0 R2 g0 ⟨g', s.soft⟩ :=
  ⟨h.1.quiet q hre, h.2.1.trans q, Nat.le_trans h.2.2.1 hre, h.2.2.2.1.quiet q, h.2.2.2.2⟩

/-- A lifted quiet step that grows `re` keeps the walk's invariant. -/
theorem kcsDIW_lift {α : Type} {m : CM Map α} (hq : QM m) (hr : RB (Map := Map) m) :
    KCS (DIW Gs R0 R2 g0) (liftS m) :=
  ⟨fun s x s' e hI => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    exact hI.step (hq.q _ _ _ e') (hr _ _ _ e').1⟩

/-- **`+sure-require-look` first**: the rest runs from `re` at least the look's end, its need's registers
the node's or fresh (`SureOK.mem`). -/
theorem kcsDIW_look {k : Need → CMS Map Unit} (sur : Sure S)
    (hk : ∀ (ned : Need) (R3 : Nat), R2 ≤ R3 → (∀ p, NMem ned p → NMem sur.ned p ∨ (R2 ≤ p ∧ p < R3)) →
      KCS (DIW Gs R0 R3 g0) (k ned)) :
    KCS (DIW Gs R0 R2 g0) (liftS (sureRequireLook sur) >>= k) :=
  ⟨fun s x s' e hI => by
    rw [bindS_apply] at e
    obtain ⟨⟨ned, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨g1, e1', rfl⟩ := liftS_some e1
    have L := sureRequireLook_spec e1'
    have q : Quiet s.g g1 := by obtain ⟨n, rfl⟩ := L.gen; exact quiet_reg _ _
    have h1 := hI.step q L.le
    have h23 : R2 ≤ g1.re := Nat.le_trans hI.2.2.1 L.le
    have h3 := (hk ned g1.re h23 fun p hp => (L.mem p hp).imp_right
      fun h => ⟨Nat.le_trans hI.2.2.1 h.1, h.2⟩).keep _ x s' e2 ⟨h1.1, h1.2.1, Nat.le_refl _, h1.2.2.2⟩
    exact ⟨h3.1, h3.2.1, Nat.le_trans h23 h3.2.2.1, h3.2.2.2⟩⟩

/-- The registers of the looked-at need meet `AskV` when the node's do. -/
theorem askV_look {R3 : Nat} {o : Nat} {sur : Sure S} {ned : Need} (h02 : R0 ≤ R2)
    (hs : ∀ p, NMem sur.ned p → p < R2 ∧ AskV Gs R0 g0.blocks o p)
    (hned : ∀ p, NMem ned p → NMem sur.ned p ∨ (R2 ≤ p ∧ p < R3)) (h23 : R2 ≤ R3) :
    ∀ p, NMem ned p → p < R3 ∧ AskV Gs R0 g0.blocks o p := fun p hp =>
  (hned p hp).elim (fun h => ⟨Nat.lt_of_lt_of_le (hs p h).1 h23, (hs p h).2⟩)
    fun h => ⟨h.2, Or.inr (Or.inl (Nat.le_trans h02 h.1))⟩

/-- `AskV` at the start, at the state of an ask (no new path into `o`). -/
theorem askV_at {s : GenSf Map} (hI : DIW Gs R0 R2 g0 s) {N : Need} {o : Nat}
    (hN : ∀ p, NMem N p → p < R2 ∧ AskV Gs R0 g0.blocks o p) :
    ∀ p, NMem N p → p < s.g.re ∧ AskV Gs R0 s.g.blocks o p := fun p hp =>
  ⟨Nat.lt_of_lt_of_le (hN p hp).1 hI.2.2.1,
    (hN p hp).2.imp_right (Or.imp_right fun h hr => h (reached_quiet hI.2.1 hI.2.2.2.2 hr))⟩

/-- **`+soft-ask` at a key below `bo`** keeps the walk's invariant. -/
theorem kcsDIW_ask {o src : Nat} {N : Need} (ho : o < g0.bo)
    (hN : ∀ p, NMem N p → p < R2 ∧ AskV Gs R0 g0.blocks o p) :
    KCS (DIW Gs R0 R2 g0) (softAsk o src N : CMS Map Unit) :=
  ⟨fun s x s' e hI => by
    unfold softAsk at e
    split at e
    · cases e; exact hI
    · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      exact ⟨di_ask hI.1 hc (hI.1.headLt hc (Nat.lt_of_lt_of_le ho (Nat.le_of_eq hI.2.1.2.symm))) hI.2.2.2.1
        (askV_at hI hN), hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2⟩⟩

/-- **`+crash-need` with an atom** (`+mede`'s ask): the head gets the atom's op first (so it has a block, and
is below `bo`), then the ask. -/
theorem kcsDIW_crashInl {o n : Nat} {N : Need} (hN : ∀ p, NMem N p → p < R2 ∧ AskV Gs R0 g0.blocks o p) :
    KCS (DIW Gs R0 R2 g0) (crashNeedS o (Sum.inl n) N : CMS Map Unit) := by
  unfold crashNeedS
  refine KCS.bind' (kcsDIW_lift QM.re' rb_re) fun r => KCS.withSoft' fun sf => KCS.ite' _ ?_
    (kcsDIW_lift (QM.addOps' _ _) (rb_addOps _ _))
  refine ⟨fun s x s' e hI => ?_⟩
  rw [bindS_apply] at e
  obtain ⟨⟨h, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨c, hc, e1⟩ := Option.map_eq_some_iff.mp e1
  cases e1
  dsimp only at e
  rw [bindS_apply] at e
  obtain ⟨⟨u, s2⟩, e2, e3⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨g2, e2', rfl⟩ := liftS_some e2
  obtain ⟨b, hb, -⟩ := addOps_spec e2' hI.1.rg.drop
  have q := quiet_addOps e2'
  have I2 := hI.step q (rb_addOps _ _ _ _ _ e2').1
  dsimp only at e3
  unfold softAsk at e3
  split at e3
  · cases e3; exact I2
  · obtain ⟨c', hc', e3⟩ := Option.map_eq_some_iff.mp e3
    cases e3
    have hcc : c' = c := by
      have : HoonMap.get s.soft o = some c' := hc'
      rw [hc] at this; cases this; rfl
    subst hcc
    exact ⟨di_ask I2.1 hc (Nat.lt_of_lt_of_le (hI.1.rg.lab _ b hb) (Nat.le_of_eq q.2.symm)) I2.2.2.2.1
      (askV_at I2 hN), I2.2.1, I2.2.2.1, I2.2.2.2.1, I2.2.2.2.2⟩

/-- **`+mede`'s loop**: ops, or asks of parts of the need. -/
theorem kcsDIW_medeLoopS (o : Nat) : ∀ (som : Noun) (ned : Need),
    (∀ p, NMem ned p → p < R2 ∧ AskV Gs R0 g0.blocks o p) →
    KCS (DIW Gs R0 R2 g0) (medeLoopS o som ned : CMS Map Unit)
  | _, Need.none, _ => by unfold medeLoopS; exact KCS.pure' _
  | som, Need.this r, _ => by unfold medeLoopS; exact kcsDIW_lift (QM.addOps' _ _) (rb_addOps _ _)
  | Noun.atom n, Need.pair p q, h => by unfold medeLoopS; exact kcsDIW_crashInl h
  | Noun.cell a b, Need.pair p q, h => by
    unfold medeLoopS
    exact KCS.bind' (kcsDIW_medeLoopS o a p fun x hx => h x (Or.inl hx)) fun _ =>
      kcsDIW_medeLoopS o b q fun x hx => h x (Or.inr hx)
  | Noun.atom n, Need.both r p q, h => by unfold medeLoopS; exact kcsDIW_crashInl h
  | Noun.cell a b, Need.both r p q, h => by
    unfold medeLoopS
    exact KCS.bind' (kcsDIW_lift (QM.addOps' _ _) (rb_addOps _ _)) fun _ =>
      KCS.bind' (kcsDIW_medeLoopS o a p fun x hx => h x (Or.inr (Or.inl hx))) fun _ =>
      kcsDIW_medeLoopS o b q fun x hx => h x (Or.inr (Or.inr hx))

/-- **`+mede`'s gate** at a node whose registers meet `AskV`. -/
theorem kcsDIW_medeGate (som : Noun) (o : Nat) (sur : Sure S) (h02 : R0 ≤ R2)
    (hs : ∀ p, NMem sur.ned p → p < R2 ∧ AskV Gs R0 g0.blocks o p) :
    KCS (DIW Gs R0 R2 g0) (do let ned ← liftS (sureRequireLook sur); medeLoopS o som ned : CMS Map Unit) :=
  kcsDIW_look sur fun ned _ h23 hned => kcsDIW_medeLoopS o som ned (askV_look h02 hs hned h23)

/-- **`+kern`'s gate** at a node below `bo` whose registers meet `AskV`. -/
theorem kcsDIW_kernGate (r o oLaz : Nat) (sur : Sure S) (ho : oLaz < g0.bo) (h02 : R0 ≤ R2)
    (hs : ∀ p, NMem sur.ned p → p < R2 ∧ AskV Gs R0 g0.blocks oLaz p) :
    KCS (DIW Gs R0 R2 g0) (do
      let ned ← liftS (sureRequireLook sur)
      if ned = Need.none then pure () else do
      let src ← (if oLaz = o then pure r else liftS (proxy r oLaz) : CMS Map Nat)
      withSoft fun sf => if sf oLaz then softAsk oLaz src ned else do
      let ops ← liftS (kernNeed src ned)
      liftS (addOps oLaz ops) : CMS Map Unit) :=
  kcsDIW_look sur fun ned _ h23 hned => KCS.ite' _ (KCS.pure' _)
    (KCS.bind' (KCS.ite' _ (KCS.pure' _) (kcsDIW_lift (QM.proxy' _ _) (rb_proxy _ _))) fun src =>
      KCS.withSoft' fun sf => KCS.ite' _ (kcsDIW_ask ho (askV_look h02 hs hned h23))
        (KCS.bind' (kcsDIW_lift (qm_kernLoop _ _ _) fun g x g' e => kur_rbP (kur_kernNeed dAx_noD _ _) g x g' trivial e)
          fun ops => kcsDIW_lift (QM.addOps' _ _) (rb_addOps _ _)))

/-- **`+collapse-lazy-atom`'s gate** at a node below `bo` whose registers meet `AskV`. -/
theorem kcsDIW_collapseGate (r o oLaz : Nat) (sur : Sure S) (ho : oLaz < g0.bo) (h02 : R0 ≤ R2)
    (hs : ∀ p, NMem sur.ned p → p < R2 ∧ AskV Gs R0 g0.blocks oLaz p) :
    KCS (DIW Gs R0 R2 g0) (collapseGateS r o oLaz sur : CMS Map Unit) := by
  unfold collapseGateS
  refine kcsDIW_look sur fun ned _ h23 hned => ?_
  have hN := askV_look h02 hs hned h23
  split
  · exact KCS.pure' _
  · exact KCS.ite' _ (KCS.pure' _) (kcsDIW_lift (QM.bind' (QM.ite' _ (QM.pure' _) (QM.proxy' _ _)) fun _ => QM.addOps' _ _)
      (rb_bind (rb_ite _ (rb_pure _) (rb_proxy _ _)) fun _ => rb_addOps _ _))
  · refine KCS.bind' (kcsDIW_lift (QM.ite' _ (QM.pure' _) (QM.proxy' _ _)) (rb_ite _ (rb_pure _) (rb_proxy _ _)))
      fun src => ?_
    unfold crashNeedS
    exact KCS.withSoft' fun sf => KCS.ite' _ (kcsDIW_ask ho hN)
      (kcsDIW_lift (qm_crashNeed _ _ _) (by unfold crashNeed; exact rb_addOps _ _))

end W

#check @bindS_apply
#check @rfrom_none
#check @DI.headLt
#check @DI.tgtLt
#check @DI.quiet
#check @reached_quiet
#check @ArgLt.quiet
#check @softV_ask
#check @AskV
#check @di_ask
#check @DIW
#check @kcsDIW_lift
#check @kcsDIW_look
#check @askV_look
#check @askV_at
#check @kcsDIW_ask
#check @kcsDIW_crashInl
#check @kcsDIW_medeLoopS
#check @kcsDIW_medeGate
#check @kcsDIW_kernGate
#check @kcsDIW_collapseGate


/-! ## The four asks -/

/-- **The nodes of a tree of the stack**: every node's registers are virtual parameters of the stack at its
label, below `re`. -/
theorem nodes_tree {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {laz : Lazy S} {t : Nat} {e0 : GEl S Γ}
    (D : DI Gs s) (he0 : e0 ∈ Gs) (hsub : ∀ x ∈ treeEs laz t, x ∈ elEs e0) :
    Nodes (fun oL sur => ∀ p, NMem sur.ned p → p < s.g.re ∧ p ∈ elsV Gs oL) t laz := by
  have h : ∀ x ∈ treeEs laz t, ∀ p, NMem x.2.sure.ned p → p < s.g.re ∧ p ∈ elsV Gs x.1 := fun x hx p hp =>
    have hv : p ∈ elsV Gs x.1 := mem_elsV.mpr ⟨e0, he0, x, hsub x hx, rfl, (mem_flatten _ _).mpr hp⟩
    ⟨D.vlt _ _ (Or.inr hv), hv⟩
  exact ⟨h (t, laz) (List.mem_cons_self ..), fun e he => h e (List.mem_cons_of_mem _ he)⟩

/-- **`+kern` at `DI`** (track C9g): at a stack holding the walked tree (every node below `bo`, its registers
virtual parameters of the stack at its label), `+kern` keeps `DI`; its register is the old `re`, which
no jump passes and which is below the new `re`; `bo` is kept. -/
theorem di_kernS {Γ : Type} {Gs : List (GEl S Γ)} {o : Nat} {laz : Lazy S} {s s' : GenSf Map} {r : Nat}
    (e : kernS o laz s = some (r, s')) (D : DI Gs s)
    (hn : Nodes (fun oL sur => oL < s.g.bo ∧ ∀ p, NMem sur.ned p → p < s.g.re ∧ p ∈ elsV Gs oL) o laz) :
    r = s.g.re ∧ DI Gs s' ∧ ArgLt s'.g.blocks s.g.re ∧ s.g.re < s'.g.re ∧ s'.g.bo = s.g.bo := by
  unfold kernS at e
  rw [bindS_apply] at e
  obtain ⟨⟨r1, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  obtain ⟨rfl, rfl⟩ := re_eq e1'
  dsimp only at e
  rw [bindS_apply, getS_apply] at e
  dsimp only [Option.bind] at e
  rw [if_neg (by simp [D.rg.drop])] at e
  rw [bindS_apply] at e
  obtain ⟨⟨u, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
  simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have D1 := D.quiet (g' := { s.g with re := s.g.re + 1 }) (quiet_re _) (Nat.le_succ _)
  have I1 : DIW Gs s.g.re (s.g.re + 1) { s.g with re := s.g.re + 1 } ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ :=
    ⟨D1, Quiet.refl _, Nat.le_refl _, D.arg, D1.rg.lab⟩
  have W := (kcsN_walkLazyS (I := DIW Gs s.g.re (s.g.re + 1) { s.g with re := s.g.re + 1 })
    (Q := fun oL sur => oL < s.g.bo ∧ ∀ p, NMem sur.ned p →
      p < s.g.re + 1 ∧ AskV Gs s.g.re ({ s.g with re := s.g.re + 1 } : Comp.Gen Map).blocks oL p)
    (fun oL sur hq => kcsDIW_kernGate s.g.re o oL sur hq.1 (Nat.le_succ _) hq.2) o laz
    (nodes_mono (fun oL sur h => ⟨h.1, fun p hp => ⟨Nat.lt_succ_of_lt (h.2 p hp).1, Or.inl (h.2 p hp).2⟩⟩) hn)).keep
    _ _ _ e2 I1
  exact ⟨rfl, W.1, W.2.2.2.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) W.2.2.1, W.2.1.2⟩

/-- A register of the kerned tree at `o` (`ofSure ⟨this r, ∅⟩`): `r` at `o`. -/
theorem tw_kerned {t z q r : Nat} (hw : TW (treeEs (ofSure (⟨Need.this r, HoonSet.empty⟩ : Sure S)) t) z q) :
    z = t ∧ q = r := by
  obtain ⟨x, hx, h1, h2⟩ := hw
  simp only [treeEs, entries_ofSure, List.mem_singleton] at hx
  subst hx
  simp [ofSure, flattenNeed] at h2
  exact ⟨h1.symm, h2⟩

/-- **`hkerf` of `kuStepsGS_of` at `DI`** (track C9g): the kerf's hop takes the top's trees (`di_hop`),
`+kern` asks at the tree's soft nodes (`di_kernS`), the kerned register (fresh, no jump passes it) is the
new root at the hop.  Needs the tree's labels below `bo` (`LL`, the field's pre). -/
theorem di_kerf {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hth : NoA nex.th)
    (s : GenSf Map) (x : Nat × Nat) (s' : GenSf Map) (hll : LL nex.laz s.g) (e : kerfS nex s = some (x, s'))
    (D : DI ((nex.goal, R, γ) :: Gs) s) :
    DI ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' := by
  unfold kerfS at e
  rw [bindS_apply] at e
  obtain ⟨⟨o, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  rw [bindS_apply] at e
  obtain ⟨⟨r, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
  simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have D1 := di_hop _ nex.laz nex.th R γ Gs rfl (fun j hj => by simp [getJmps] at hj; subst hj; exact hth) rfl s o s1 e1 D
  have hb1 : s.g.bo ≤ s1.g.bo := by
    obtain ⟨g1, e1', rfl⟩ := liftS_some e1
    exact (rb_emit _ _ _ _ e1').2
  have hoB : o < s1.g.bo := (D1.fit _ (List.mem_cons_self ..) _ _ rfl).2.1
  have NT := nodes_tree D1 (List.mem_cons_self ..) (t := o) (laz := nex.laz)
    (fun x hx => by simp only [elEs, gTree_next, List.mem_append]; exact Or.inl hx)
  obtain ⟨rfl, D2, hA, hlt, hbo2⟩ := di_kernS e2 D1
    ⟨⟨hoB, NT.1⟩, fun e he => ⟨Nat.lt_of_lt_of_le (hll.2 e he) hb1, NT.2 e he⟩⟩
  refine D2.subFresh hA (fun e' he' z q hw => ?_) (fun e' he' laz' th' hg => ?_) (elOK_top (elOK_next _ _ _ _ _))
  · rcases List.mem_cons.mp he' with rfl | he'
    · rcases elEs_next_riders (a := nex.laz) hw with hw | hw
      · obtain ⟨rfl, rfl⟩ := tw_kerned hw
        exact Or.inr ⟨Nat.le_refl _, hlt, by rw [hbo2]; exact hoB⟩
      · exact Or.inl ⟨_, List.mem_cons_self .., hw⟩
    · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', hw⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · cases hg; exact ⟨_, List.mem_cons_self .., _, rfl⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', laz', hg⟩

/-- **`hlazyShut` of `kuStepsGS_of` at `DI`** (track C9g): the rider, read at the goal's target `o`, kerned
there (`di_kernS`); its register (fresh) is the new rider's root at `o`.  Needs the rider's labels below
`bo` (`LL`) and the goal's target to be `o` (the field). -/
theorem di_lazyShut {Γ : Type} (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : Lazy S) (s' : GenSf Map) (hll : LL laz s.g) (e : lazyShutS o laz s = some (x, s'))
    (D : DI ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s) : DI ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s' := by
  unfold lazyShutS withSoft at e
  dsimp only at e
  split at e
  · simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact D
  rw [bindS_apply] at e
  obtain ⟨⟨r, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
  simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hoB : o < s.g.bo := (D.fit _ (List.mem_cons_self ..) _ _ rfl).2.1
  have hsub : ∀ x ∈ treeEs laz o, x ∈ elEs ((CGoalL.next l0 (jmp0 o), laz :: R, γ) : GEl S Γ) := fun x hx => by
    simp only [elEs, List.flatMap_cons, List.mem_append]
    exact Or.inr (Or.inl (by simpa [riderEs, gTgts, treeEs, jmp0] using hx))
  have NT := nodes_tree D (List.mem_cons_self ..) hsub
  obtain ⟨rfl, D2, hA, hlt, hbo2⟩ := di_kernS e2 D ⟨⟨hoB, NT.1⟩, fun e he => ⟨hll.2 e he, NT.2 e he⟩⟩
  refine D2.subFresh hA (fun e' he' z q hw => ?_) (fun e' he' laz' th' hg => ?_) (fun e' he' => ?_)
  · rcases List.mem_cons.mp he' with rfl | he'
    · obtain ⟨y, hy, h1, h2⟩ := hw
      simp only [elEs, List.flatMap_cons, List.mem_append] at hy
      rcases hy with hy | hy | hy
      · exact Or.inl ⟨_, List.mem_cons_self .., y, by simp only [elEs, List.flatMap_cons, List.mem_append]; exact Or.inl hy, h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := tw_kerned (t := o) ⟨y, by simpa [riderEs, gTgts, treeEs, entries_ofSure, jmp0] using hy, h1, h2⟩
        exact Or.inr ⟨Nat.le_refl _, hlt, by rw [hbo2]; exact hoB⟩
      · exact Or.inl ⟨_, List.mem_cons_self .., y, by
          simp only [elEs, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr hy), h1, h2⟩
    · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', hw⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · cases hg; exact ⟨_, List.mem_cons_self .., _, rfl⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', laz', hg⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · exact ⟨_, List.mem_cons_self .., fun _ => elOK_next _ _ _ _ _⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', id⟩

/-- **`hmede` of `kuStepsGS_of` at `DI`** (track C9g): the mede's hop takes the top's trees (`di_hop`), its
walk asks only after an op in the entry's head (`kcsDIW_crashInl`: the head has a block, so no `LL`), and
the top's tree becomes the bunt tree (`di_drop`). -/
theorem di_mede {Γ : Type} (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hth : NoA th) (s : GenSf Map) (o : Nat) (s' : GenSf Map) (e : medeLS th som laz s = some (o, s'))
    (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s) : DI ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs) s' := by
  unfold medeLS at e
  rw [bindS_apply] at e
  obtain ⟨⟨o1, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  have D1 := di_hop _ laz th R γ Gs rfl (fun j hj => by simp [getJmps] at hj; subst hj; exact hth) rfl s o1 s1 e1 D
  rw [bindS_apply, getS_apply] at e
  dsimp only [Option.bind] at e
  rw [if_neg (by simp [D1.rg.drop])] at e
  rw [bindS_apply] at e
  obtain ⟨⟨u, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
  simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have NT := nodes_tree D1 (List.mem_cons_self ..) (t := o1) (laz := laz)
    (fun x hx => by simp only [elEs, gTree_next, List.mem_append]; exact Or.inl hx)
  have W := (kcsN_walkLazyS (I := DIW ((CGoalL.next laz (jmp0 o1), R, γ) :: Gs) s1.g.re s1.g.re s1.g)
    (Q := fun oL sur => ∀ p, NMem sur.ned p → p < s1.g.re ∧ AskV ((CGoalL.next laz (jmp0 o1), R, γ) :: Gs) s1.g.re s1.g.blocks oL p)
    (fun oL sur hq => kcsDIW_medeGate som oL sur (Nat.le_refl _) hq) o1 laz
    (nodes_mono (fun oL sur h p hp => ⟨(h p hp).1, Or.inl (h p hp).2⟩) NT)).keep _ _ _ e2
    ⟨D1, Quiet.refl _, Nat.le_refl _, D1.arg, D1.rg.lab⟩
  exact di_drop laz (jmp0 o1) R γ Gs _ W.1

#check @nodes_tree
#check @di_kernS
#check @tw_kerned
#check @di_kerf
#check @di_lazyShut
#check @di_mede
#print axioms di_kerf
#print axioms di_lazyShut
#print axioms di_mede

end Raw
end SkaModel
end Formalization
