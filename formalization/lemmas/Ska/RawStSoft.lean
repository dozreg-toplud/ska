import lemmas.Ska.RawStSix
import lemmas.Compiler.CompSccLoopSoftOk

/-!
# The soft steps of `CMS` along `RG` (track O9)

`QuietOn (·.g)`: every run is quiet on the `Gen` part (`QuietOn` of `RawStRun.lean`, the
generalization of `QM` to a projection).  Kept by `pure`, `bind`, `if`, `fail`, `get`, a lifted
`QM` step (`QuietOn.liftS`), `withSoft`, `+soft-ask`, `+soft-new`, `+walk-lazy` in `CMS`; hence
`kernS` (`+kern` with `+soft-ask`) and `lazyShutS`.  With `GTrip.quiet` they have every triple.
The steps that emit: `hr_kerfS` (`+kerf` in `CMS`) and `hr_softBond` (`+soft-bond`: three hops
before the call, the soft entry moved; the new lazy entry is the middle hop, a new label).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S] {A : Nat → Prop}

namespace QuietOn

variable {σ : Type} {π : σ → Comp.Gen Map}

theorem pure' {α : Type} (a : α) : QuietOn π (pure a : StateT σ Option α) :=
  ⟨fun s x s' e => by cases e; exact Quiet.refl _⟩

theorem bind' {α β : Type} {m : StateT σ Option α} {f : α → StateT σ Option β} (hm : QuietOn π m)
    (hf : ∀ a, QuietOn π (f a)) : QuietOn π (m >>= f) :=
  ⟨fun s x s' e => by
    rw [sbind_apply] at e
    obtain ⟨⟨a, s1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp e
    exact (hm.q s a s1 h1).trans ((hf a).q s1 x s' h2)⟩

theorem fail {α : Type} : QuietOn π (fun _ => Option.none : StateT σ Option α) := ⟨fun _ _ _ e => by cases e⟩

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : StateT σ Option α} (ha : QuietOn π a) (hb : QuietOn π b) :
    QuietOn π (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A step that leaves the projection as it is. -/
theorem same {α : Type} {m : StateT σ Option α} (h : ∀ s x s', m s = some (x, s') → π s' = π s) : QuietOn π m :=
  ⟨fun s x s' e => by rw [h s x s' e]; exact Quiet.refl _⟩

theorem get' : QuietOn π (get : StateT σ Option σ) :=
  same fun s x s' e => by
    have h : (get : StateT σ Option σ) s = some (s, s) := rfl
    rw [h] at e; cases e; rfl

end QuietOn

/-- **A lifted `QM` step** is quiet on the `Gen` part. -/
theorem QuietOn.liftS {α : Type} {m : CM Map α} (hm : QM m) : QuietOn (fun s : GenSf Map => s.g) (Comp.liftS m) :=
  ⟨fun s x s' e => by
    unfold Comp.liftS at e
    obtain ⟨⟨a, g'⟩, e1, e2⟩ := Option.map_eq_some_iff.mp e
    simp only [Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact hm.q s.g a g' e1⟩

theorem qs_withSoft {α : Type} {k : (Nat → Bool) → CMS Map α} (h : ∀ f, QuietOn (fun s : GenSf Map => s.g) (k f)) :
    QuietOn (fun s : GenSf Map => s.g) (withSoft k) :=
  ⟨fun s x s' e => (h s.isSoft).q s x s' e⟩

/-- `head:(~(got by soft.gen) o)` (track L1) keeps the state. -/
theorem qs_softHead (o : Nat) : QuietOn (fun s : GenSf Map => s.g) (softHead o : CMS Map Nat) :=
  QuietOn.same fun s x s' e => by
    unfold softHead at e
    obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    rfl

theorem qs_softAsk (o src : Nat) (ned : Need) : QuietOn (fun s : GenSf Map => s.g) (softAsk o src ned : CMS Map Unit) :=
  QuietOn.same fun s x s' e => by
    unfold softAsk at e
    split at e
    · cases e; rfl
    · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
      cases e; rfl

/-- **`+soft-ask` keeps the soft clause** and adds no label `plain` / `last` (track O16): it changes
`req` only. -/
theorem softAsk_soft {o src : Nat} {ned : Need} {s s' : GenSf Map} (e : softAsk o src ned s = some ((), s'))
    (H : SoftI s.g s.soft) : s'.g = s.g ∧ SoftI s'.g s'.soft ∧ ∀ x, PL s'.soft x → PL s.soft x := by
  unfold softAsk at e
  split at e
  · cases e; exact ⟨rfl, H, fun _ hx => hx⟩
  · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    exact ⟨rfl, (H.ask hc _).1, (H.ask hc _).2⟩

theorem qs_softNew (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (pro out : Nat)
    (aux : Option (Nat × Noun)) :
    QuietOn (fun s : GenSf Map => s.g) (softNew o kin b rin ned sur pro out aux : CMS Map Unit) :=
  QuietOn.same fun s x s' e => by unfold softNew at e; cases e; rfl

mutual
theorem qs_walkLazyS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, QuietOn (fun s : GenSf Map => s.g) (f o s)) :
    ∀ (o : Nat) (l : Lazy S), QuietOn (fun s : GenSf Map => s.g) (walkLazyS f o l)
  | o, mk s fk bd => by
    rw [walkLazyS]
    exact QuietOn.bind' (hf o s) fun _ => QuietOn.ite' _ (QuietOn.pure' _)
      (QuietOn.bind' (qs_walkForksS hf fk) fun _ => qs_walkBondsS hf bd)

theorem qs_walkForksS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, QuietOn (fun s : GenSf Map => s.g) (f o s)) :
    ∀ (l : List ((Nat × Lazy S) × (Nat × Lazy S))), QuietOn (fun s : GenSf Map => s.g) (walkForksS f l)
  | [] => by rw [walkForksS]; exact QuietOn.pure' _
  | ((oy, y), (on, n)) :: rest => by
    rw [walkForksS]
    exact QuietOn.bind' (qs_walkLazyS hf oy y) fun _ => QuietOn.bind' (qs_walkLazyS hf on n) fun _ =>
      qs_walkForksS hf rest

theorem qs_walkBondsS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, QuietOn (fun s : GenSf Map => s.g) (f o s)) :
    ∀ (l : List (Nat × Lazy S)), QuietOn (fun s : GenSf Map => s.g) (walkBondsS f l)
  | [] => by rw [walkBondsS]; exact QuietOn.pure' _
  | (o, l) :: rest => by
    rw [walkBondsS]
    exact QuietOn.bind' (qs_walkLazyS hf o l) fun _ => qs_walkBondsS hf rest
end

/-- **`+kern` with `+soft-ask`** makes no label. -/
theorem qs_kernS (o : Nat) (laz : Lazy S) : QuietOn (fun s : GenSf Map => s.g) (kernS o laz : CMS Map Nat) := by
  unfold kernS
  refine QuietOn.bind' (QuietOn.liftS QM.re') fun r => QuietOn.bind' QuietOn.get' fun s => ?_
  refine QuietOn.ite' _ (QuietOn.pure' _) (QuietOn.bind' (qs_walkLazyS (fun oLaz sur => ?_) o laz) fun _ => QuietOn.pure' _)
  refine QuietOn.bind' (QuietOn.liftS (qm_sureRequireLook _)) fun ned => QuietOn.ite' _ (QuietOn.pure' _) ?_
  refine QuietOn.bind' (QuietOn.ite' _ (QuietOn.pure' _) (QuietOn.liftS (QM.proxy' _ _))) fun src =>
    qs_withSoft fun sf => QuietOn.ite' _ (qs_softAsk _ _ _) ?_
  exact QuietOn.bind' (QuietOn.liftS (qm_kernLoop _ _ _)) fun ops => QuietOn.liftS (QM.addOps' _ _)

theorem qs_lazyShutS (o : Nat) (laz : Lazy S) : QuietOn (fun s : GenSf Map => s.g) (lazyShutS o laz : CMS Map (Lazy S)) := by
  unfold lazyShutS
  exact qs_withSoft fun sf => QuietOn.ite' _ (QuietOn.pure' _) (QuietOn.bind' (qs_kernS o laz) fun _ => QuietOn.pure' _)

/-- **`+kerf` in `CMS`**: the hop to the goal, then `kernS`. -/
theorem hr_kerfS {T : Nat → Prop} (nex : NextL S) :
    GTrip (fun s : GenSf Map => s.g) T A (fun s => PreJ T nex.th s.g) (kerfS nex : CMS Map (Nat × Nat))
      (fun x s => JFit s.g (jmp0 x.1)) := by
  unfold kerfS
  exact GTrip.bind' (GTrip.lift (hr_hop _ _)) fun o =>
    GTrip.bind' (GTrip.quiet (qs_kernS _ _) (fun s s' F h => h.fr F)) fun _ => GTrip.pure' fun g h => h

theorem hr_lazyShutS {T : Nat → Prop} {P : GenSf Map → Prop} (hP : ∀ s s', Fr T s.g s'.g → P s → P s') (o : Nat)
    (laz : Lazy S) :
    GTrip (fun s : GenSf Map => s.g) T A P (lazyShutS o laz : CMS Map (Lazy S)) (fun _ => P) :=
  GTrip.quiet (qs_lazyShutS _ _) hP

/-- **`+soft-bond`**: three hops before the call (to the goal, then each to the last), the entry
moved to the middle one; the result's jump is `JFit`, passes nothing, and its one lazy entry (the
middle hop) is a new label, above any bound `B` of the start's `bo`; so is its jump's target (track O11). -/
theorem hr_softBond {T : Nat → Prop} (B : Nat) (nex : NextL S) (region : List Nat) :
    GTrip (fun s : GenSf Map => s.g) T A (fun s => PreJ T nex.th s.g ∧ B ≤ s.g.bo) (softBond nex region : CMS Map (NextL S))
      (fun x s => JFit s.g x.th ∧ x.th.args = [] ∧ B ≤ x.th.there ∧
        ∀ y ∈ Labs (entries x.laz), 1 ≤ y ∧ y < s.g.bo ∧ B ≤ y) := by
  refine GTrip.local fun B' => ?_
  unfold softBond
  refine GTrip.bind' (GTrip.lift (hr_emitHop (P := fun g => (PreJ T nex.th g ∧ B ≤ g.bo) ∧ B' ≤ g.bo) [] nex.th
    (fun g _ h => ⟨h.1.1.1, Or.inl h.1.1.2⟩)
    (fun g g' F h => ⟨⟨⟨h.1.1.1.fr F, h.1.1.2⟩, Nat.le_trans h.1.2 F.bo⟩, Nat.le_trans h.2 F.bo⟩))) fun l => ?_
  refine GTrip.conseq (P := fun s => JFit s.g (jmp0 l) ∧ B ≤ l ∧ B' ≤ l) ?_
    (fun s h => ⟨h.2.1, h.2.2 B fun g hg => hg.1.2, h.2.2 B' fun g hg => hg.2⟩) (fun _ _ h => h)
  refine GTrip.bind' (GTrip.lift (hr_emitHop (P := fun g => JFit g (jmp0 l) ∧ B ≤ l ∧ B' ≤ l) [] (jmp0 l)
    (fun g _ h => ⟨h.1, Or.inr h.2.2⟩) (fun g g' F h => ⟨h.1.fr F, h.2⟩))) fun o => ?_
  refine GTrip.conseq (P := fun s => JFit s.g (jmp0 o) ∧ B ≤ o ∧ B' ≤ o) ?_
    (fun s h => ⟨h.2.1, h.2.2 B fun g hg => Nat.le_of_lt (Nat.lt_of_le_of_lt hg.2.1 hg.1.2.1),
      h.2.2 B' fun g hg => Nat.le_of_lt (Nat.lt_of_le_of_lt hg.2.2 hg.1.2.1)⟩) (fun _ _ h => h)
  refine GTrip.bind' (GTrip.lift (hr_emitHop (P := fun g => JFit g (jmp0 o) ∧ B ≤ o ∧ B' ≤ o) [] (jmp0 o)
    (fun g _ h => ⟨h.1, Or.inr h.2.2⟩) (fun g g' F h => ⟨h.1.fr F, h.2⟩))) fun hb => ?_
  refine GTrip.bind' (GTrip.quiet (P := fun s => (JFit s.g (jmp0 o) ∧ B ≤ o ∧ B' ≤ o) ∧ JFit s.g (jmp0 hb) ∧
      ∀ B'', (∀ g, (JFit g (jmp0 o) ∧ B ≤ o ∧ B' ≤ o) → B'' ≤ g.bo) → B'' ≤ hb)
    (QuietOn.liftS (QM.setTag' _ _)) (fun s s' F h => ⟨⟨h.1.1.fr F, h.1.2⟩, h.2.1.fr F, h.2.2⟩)) fun _ => ?_
  refine ⟨fun s x s' R p e => ?_⟩
  obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
  cases e
  refine ⟨R, ⟨Fr.refl _ _, Keep.refl _ _⟩, p.2.1, rfl,
    p.2.2 B fun g hg => Nat.le_of_lt (Nat.lt_of_le_of_lt hg.2.1 hg.1.2.1), fun y hy => ?_⟩
  simp only [Labs, entries, bondEntries, forkEntries, ofSure, List.map_cons, List.map_nil, List.map_append,
    List.append_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  subst hy
  exact ⟨p.1.1.1, p.1.1.2.1, p.1.2.1⟩

theorem qs_crashNeedS (o : Nat) (atom : Sum Nat Nat) (ned : Need) :
    QuietOn (fun s : GenSf Map => s.g) (crashNeedS o atom ned : CMS Map Unit) := by
  cases atom with
  | inr p =>
    rw [crashNeedS]
    exact qs_withSoft fun sf => QuietOn.ite' _ (qs_softAsk _ _ _) (QuietOn.liftS (qm_crashNeed _ _ _))
  | inl n =>
    rw [crashNeedS]
    exact QuietOn.bind' (QuietOn.liftS QM.re') fun r => qs_withSoft fun sf =>
      QuietOn.ite' _ (QuietOn.bind' (qs_softHead _) fun _ =>
          QuietOn.bind' (QuietOn.liftS (QM.addOps' _ _)) fun _ => qs_softAsk _ _ _)
        (QuietOn.liftS (QM.addOps' _ _))

theorem qs_medeLoopS (o : Nat) : ∀ (som : Noun) (ned : Need), QuietOn (fun s : GenSf Map => s.g) (medeLoopS o som ned : CMS Map Unit)
  | _, Need.none => by rw [medeLoopS]; exact QuietOn.pure' _
  | _, Need.this _ => by rw [medeLoopS]; exact QuietOn.liftS (QM.addOps' _ _)
  | Noun.atom _, Need.pair _ _ => by rw [medeLoopS]; exact qs_crashNeedS _ _ _
  | Noun.cell a b, Need.pair p q => by
    rw [medeLoopS]; exact QuietOn.bind' (qs_medeLoopS o a p) fun _ => qs_medeLoopS o b q
  | Noun.atom _, Need.both _ _ _ => by rw [medeLoopS]; exact qs_crashNeedS _ _ _
  | Noun.cell a b, Need.both _ h t => by
    rw [medeLoopS]
    exact QuietOn.bind' (QuietOn.liftS (QM.addOps' _ _)) fun _ => QuietOn.bind' (qs_medeLoopS o a h) fun _ =>
      qs_medeLoopS o b t

theorem qs_collapseGateS (r o oLaz : Nat) (sur : Sure S) :
    QuietOn (fun s : GenSf Map => s.g) (collapseGateS r o oLaz sur : CMS Map Unit) := by
  unfold collapseGateS
  refine QuietOn.bind' (QuietOn.liftS (qm_sureRequireLook _)) fun ned => ?_
  split
  · exact QuietOn.pure' _
  · exact QuietOn.ite' _ (QuietOn.pure' _)
      (QuietOn.liftS (QM.bind' (QM.ite' _ (QM.pure' _) (QM.proxy' _ _)) fun _ => QM.addOps' _ _))
  · exact QuietOn.bind' (QuietOn.liftS (QM.ite' _ (QM.pure' _) (QM.proxy' _ _))) fun _ => qs_crashNeedS _ _ _

/-- **`+mede` reading `soft.gen`**: the hop to the goal, then quiet steps. -/
theorem hr_medeLS {T : Nat → Prop} (th : Jmp) (som : Noun) (laz : Lazy S) :
    GTrip (fun s : GenSf Map => s.g) T A (fun s => PreJ T th s.g) (medeLS th som laz : CMS Map Nat)
      (fun o s => JFit s.g (jmp0 o)) := by
  unfold medeLS
  refine GTrip.bind' (GTrip.lift (hr_hop _ _)) fun o =>
    GTrip.bind' (GTrip.quiet QuietOn.get' (fun s s' F h => h.fr F)) fun s => ?_
  refine GTrip.ite' _ (GTrip.pure' fun g h => h) ?_
  exact GTrip.bind' (GTrip.quiet (qs_walkLazyS (fun o s => QuietOn.bind' (QuietOn.liftS (qm_sureRequireLook _))
    fun _ => qs_medeLoopS _ _ _) _ _) (fun s s' F h => h.fr F)) fun _ => GTrip.pure' fun g h => h

theorem jfit_jmp0 {g : Comp.Gen Map} {th : Jmp} (h : JFit g th) (ha : th.args = []) : JFit g (jmp0 th.there) := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨a, b, fun b' hb' => by have := c b' hb'; rw [ha] at this; exact this, fun _ => rfl⟩

/-- The register and block of `+collapse-lazy-atom`: the goal's target or a new `%bom` block. -/
theorem hr_collapseHead {T : Nat → Prop} (B : Nat) (ned : Need) (there : Nat) :
    GTrip id T A (fun g => JFit g (jmp0 there) ∧ B ≤ g.bo) (collapseHead ned there : CM Map (Nat × Nat))
      (fun x g => JFit g (jmp0 x.2) ∧ (x.2 = there ∨ B ≤ x.2)) := by
  have st : ∀ g g' : Comp.Gen Map, Fr T g g' → JFit g (jmp0 there) ∧ B ≤ g.bo → JFit g' (jmp0 there) ∧ B ≤ g'.bo :=
    fun g g' F h => ⟨h.1.fr F, Nat.le_trans h.2 F.bo⟩
  have em : GTrip id T A (fun g => JFit g (jmp0 there) ∧ B ≤ g.bo) (emit ⟨[], [], Termin.bom Option.none⟩ : CM Map Nat)
      (fun o g => JFit g (jmp0 o) ∧ (o = there ∨ B ≤ o)) :=
    GTrip.conseq (GTrip.emit' (fun g _ _ j hj => by simp [finJumps] at hj) (fun _ _ _ _ j hj => by simp [finJumps] at hj) st)
      (fun _ h => h) (fun o g h => ⟨h.2.2.1 rfl, Or.inr (h.2.2.2 B fun g hg => hg.2)⟩)
  unfold collapseHead
  split
  · exact GTrip.pure' fun g h => ⟨h.1, Or.inl rfl⟩
  · exact GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') st) fun r => GTrip.pure' fun g h => ⟨h.1, Or.inl rfl⟩
  · exact GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') st) fun r => GTrip.bind' em fun o => GTrip.pure' fun g h => h
  · exact GTrip.bind' em fun o => GTrip.pure' fun g h => h

/-- **`+collapse-lazy-atom` reading `soft.gen`**: the block it answers is the goal's target or new. -/
theorem hr_collapseLazyAtomLS {T : Nat → Prop} (B : Nat) (nex : NextL S) :
    GTrip (fun s : GenSf Map => s.g) T A (fun s => JFit s.g nex.th ∧ B ≤ s.g.bo)
      (collapseLazyAtomLS nex : CMS Map (Option (Nat × Nat)))
      (fun x s => ∀ r o, x = some (r, o) → JFit s.g (jmp0 o) ∧ (o = nex.th.there ∨ B ≤ o)) := by
  unfold collapseLazyAtomLS
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha]; exact GTrip.fail
  rw [if_neg ha]
  have ha' : nex.th.args = [] := Decidable.of_not_not ha
  refine GTrip.ite' _ (GTrip.pure' fun s h r o e => by cases e) ?_
  refine GTrip.conseq (P := fun s => JFit s.g (jmp0 nex.th.there) ∧ B ≤ s.g.bo) ?_
    (fun s h => ⟨jfit_jmp0 h.1 ha', h.2⟩) (fun _ _ h => h)
  refine GTrip.bind' (GTrip.quiet (QuietOn.liftS (qm_sureRequireLook _))
    (fun s s' F h => ⟨h.1.fr F, Nat.le_trans h.2 F.bo⟩)) fun ned => ?_
  refine GTrip.bind' (GTrip.lift (hr_collapseHead B ned nex.th.there)) fun x => ?_
  rcases x with ⟨r, there⟩
  have st : ∀ s s' : GenSf Map, Fr T s.g s'.g → (JFit s.g (jmp0 there) ∧ (there = nex.th.there ∨ B ≤ there)) →
      (JFit s'.g (jmp0 there) ∧ (there = nex.th.there ∨ B ≤ there)) := fun s s' F h => ⟨h.1.fr F, h.2⟩
  refine GTrip.bind' (GTrip.quiet QuietOn.get' st) fun s => ?_
  refine GTrip.ite' _ (GTrip.pure' fun g h r' o' e => by cases e; exact h) ?_
  exact GTrip.bind' (GTrip.quiet (qs_walkLazyS (fun _ _ => qs_collapseGateS _ _ _ _) _ _) st) fun _ =>
    GTrip.pure' fun g h r' o' e => by cases e; exact h

/-! ## The req-only steps on the soft clause (moved from `RawStSoftEmit.lean`; track O18) -/

/-- A soft entry without its `req`. -/
def softBare (c : SoftCall) : SoftCall := { c with req := [] }

theorem SoftEnt.bare {g : Comp.Gen Map} {e e' : SoftCall} (hb : softBare e' = softBare e) (E : SoftEnt g e) :
    SoftEnt g e' := by
  have k : e'.kin = e.kin := (congrArg SoftCall.kin hb :)
  have p : e'.plain = e.plain := (congrArg SoftCall.plain hb :)
  have ou : e'.out = e.out := (congrArg SoftCall.out hb :)
  have l : e'.last = e.last := (congrArg SoftCall.last hb :)
  have a : e'.aux = e.aux := (congrArg SoftCall.aux hb :)
  exact ⟨by rw [k, p, ou]; exact E.plain0, by rw [k, p, ou]; exact E.plain2, by rw [k, l, p]; exact E.last,
    by rw [k, a]; exact E.epil⟩

theorem softApart_bare {k k' : Nat} {e1 e1' e2 e2' : SoftCall} (h1 : softBare e1' = softBare e1)
    (h2 : softBare e2' = softBare e2) (H : SoftApart (k, e1) (k', e2)) : SoftApart (k, e1') (k', e2') := by
  have a1 : e1'.head = e1.head := (congrArg SoftCall.head h1 :)
  have b1 : e1'.last = e1.last := (congrArg SoftCall.last h1 :)
  have c1 : e1'.plain = e1.plain := (congrArg SoftCall.plain h1 :)
  have d1 : e1'.aux = e1.aux := (congrArg SoftCall.aux h1 :)
  have p2 : e2'.plain = e2.plain := (congrArg SoftCall.plain h2 :)
  have l2 : e2'.last = e2.last := (congrArg SoftCall.last h2 :)
  intro x hx
  have hx' : SoftLab e1 x := by
    unfold SoftLab at hx ⊢; rw [a1, b1, c1, d1] at hx; exact hx
  show x ≠ e2'.plain ∧ x ≠ e2'.last
  rw [p2, l2]; exact H x hx'

/-- **The soft entries of `M0` but their `req`** (`+soft-ask` adds to `req` only). -/
def SoftAs (M0 : Map SoftCall) (s : GenSf Map) : Prop :=
  ∀ k, (HoonMap.get s.soft k).map softBare = (HoonMap.get M0 k).map softBare

/-- **`liftS` and `+soft-ask` keep `SoftAs`** (track O18). -/
theorem keptAsk_softAs (M0 : Map SoftCall) : Compiler.KeptAsk (SoftAs M0) where
  lift := fun m => ⟨fun s x s' h hI => by
    unfold liftS at h
    obtain ⟨⟨a, g1⟩, -, e⟩ := Option.map_eq_some_iff.mp h
    cases e; exact hI⟩
  ask := fun o src ned => ⟨fun s x s' h hI k => by
    unfold softAsk at h
    split at h
    · cases h; exact hI k
    · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      rw [← hI k]
      show (HoonMap.get (HoonMap.put s.soft o { c with req := (src, ned) :: c.req }) k).map softBare = _
      rw [HoonMap.get_put]
      split
      · rename_i hk; rw [hk, hc]; rfl
      · rfl⟩


theorem keptI_softAs (M0 : Map SoftCall) : KeptI (SoftAs M0) :=
  ⟨fun {_ m} _ => (keptAsk_softAs M0).lift m, (keptAsk_softAs M0).ask⟩

/-- **The entries of `sm` but their `req`** keep the soft clause and add no `plain` / `last` (track O18). -/
theorem SoftI.as {g : Comp.Gen Map} {sm sm' : Map SoftCall} (H : SoftI g sm)
    (hA : ∀ k, (HoonMap.get sm' k).map softBare = (HoonMap.get sm k).map softBare) :
    SoftI g sm' ∧ ∀ x, PL sm' x → PL sm x := by
  have back : ∀ k e', HoonMap.get sm' k = some e' → ∃ e, HoonMap.get sm k = some e ∧ softBare e' = softBare e :=
    fun k e' he' => by
      have hk := hA k; rw [he'] at hk
      cases hs : HoonMap.get sm k with
      | none => rw [hs] at hk; cases hk
      | some e => rw [hs] at hk; exact ⟨e, rfl, Option.some.inj hk⟩
  have lab : ∀ {e e' : SoftCall}, softBare e' = softBare e → ∀ x, SoftLab e' x → SoftLab e x := fun {e e'} hb x hx => by
    have a1 : e'.head = e.head := (congrArg SoftCall.head hb :)
    have b1 : e'.last = e.last := (congrArg SoftCall.last hb :)
    have c1 : e'.plain = e.plain := (congrArg SoftCall.plain hb :)
    have d1 : e'.aux = e.aux := (congrArg SoftCall.aux hb :)
    unfold SoftLab at hx ⊢; rw [a1, b1, c1, d1] at hx; exact hx
  refine ⟨⟨⟨fun k e' he' => ?_, fun k e1' k' e2' h1 h2 hne => ?_⟩, fun k e' he' => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨e, he, hb⟩ := back k e' he'
    exact (H.ok.1 k e he).bare hb
  · obtain ⟨e1, he1, hb1⟩ := back k e1' h1
    obtain ⟨e2, he2, hb2⟩ := back k' e2' h2
    exact softApart_bare hb1 hb2 (H.ok.2 k e1 k' e2 he1 he2 hne)
  · obtain ⟨e, he, hb⟩ := back k e' he'
    exact ⟨(H.lab k e he).1, fun x hx => (H.lab k e he).2 x (lab hb x hx)⟩
  · obtain ⟨k, e', he', hx⟩ := hx
    obtain ⟨e, he, hb⟩ := back k e' he'
    have b1 : e'.last = e.last := (congrArg SoftCall.last hb :)
    have c1 : e'.plain = e.plain := (congrArg SoftCall.plain hb :)
    exact ⟨k, e, he, by rw [← b1, ← c1]; exact hx⟩

/-- **`OSt` at the entries of its map but their `req`** (track O18). -/
theorem OSt.as {goal : CGoalL S} {g0 g : Comp.Gen Map} {sm0 sm sm1 : Map SoftCall} (O : OSt goal g0 g sm0 sm)
    (hA : ∀ k, (HoonMap.get sm1 k).map softBare = (HoonMap.get sm k).map softBare) :
    OSt goal g0 g sm0 sm1 ∧ ∀ x, PL sm1 x → PL sm x := by
  obtain ⟨H, hp⟩ := O.soft.as hA
  exact ⟨O.bare H fun x h => Or.inl (hp x h), hp⟩

/-- **A req-only step** keeps the entries but their `req` (track O18). -/
theorem softAs_step {α : Type} {m : CMS Map α} (hm : ∀ M0, KCS (SoftAs M0) m) {s s' : GenSf Map} {x : α}
    (e : m s = some (x, s')) : ∀ k, (HoonMap.get s'.soft k).map softBare = (HoonMap.get s.soft k).map softBare :=
  (hm s.soft).keep s x s' e fun _ => rfl

/-- **A req-only step** (one that keeps every `SoftAs`: `+kern`, `+kerf`, `+lazy-shut`, `+mede`,
`+collapse-lazy-atom`) moves `OSt` from the soft map of its start to the one of its end (track O18). -/
theorem OSt.ask {α : Type} {goal : CGoalL S} {g0 g : Comp.Gen Map} {sm0 : Map SoftCall} {m : CMS Map α}
    (hm : ∀ M0, KCS (SoftAs M0) m) {s s' : GenSf Map} {x : α} (e : m s = some (x, s'))
    (O : OSt goal g0 g sm0 s.soft) : OSt goal g0 g sm0 s'.soft ∧ ∀ x, PL s'.soft x → PL s.soft x :=
  O.as (softAs_step hm e)

#check @qs_kernS
#check @keptAsk_softAs
#check @SoftI.as
#check @OSt.ask
#check @OSt.as
#check @softAs_step
#check @hr_kerfS
#check @hr_softBond
#check @hr_medeLS
#check @hr_collapseLazyAtomLS
#check @softAsk_soft

end Raw
end SkaModel
end Formalization
