import lemmas.Ska.RawInvCLKURunM
import lemmas.Ska.RawStCases
import lemmas.Ska.RawInvCLKUCopy
import lemmas.Ska.RawInvCLKUSplit

/-!
# The count through the soft run `runLCS2` (track O21)

README Gaps 14, `GX` through `runLCS2` (O19 section 7.1).  `kurT` over the projection
`GenSf.g` (`RawInvCLKURun.lean`): every run of `runLCS2` from an `LG` goal returns an `LG`
result, grows `re` and `bo`, and has the count from the goal's tree to the result's
(`kurs_run`); so the registers of the result's whole lazy tree are distinct and below `re`
when the goal's are (`gx_runLCS2`, the executed mode 64 of `RawStRunCheck`).

* `RBS m`: a step of `CMS` grows `re` and `bo` of the `Gen` part (the count at `[]`);
  `rbs_bind`, `rbs_pure`, `rbs_ite`, `rbs_withSoft`, `rbs_get`, `rbs_liftS`, `rbs_same`,
  `rbs_walkLazyS`; `kurs_rb`, `kuLift_liftS`.
* `KUStepsS`: the facts the induction rests on beyond `KUSteps`: `+crash-need` of the soft run
  (`crashNeedS`: its model is being changed, track L1, so it is a field and is not unfolded here),
  `+fork`, `+fork-sure`, `+sect`, `+past` of a fork (`pastFork`), `+leap`.
* The soft steps: `rbs_medeLS`, `rbs_collapseLazyAtomLS`, `kurs_kernS`, `kurs_kerfS`,
  `kurs_lazyShutS`, `kurs_softBond`, `kus_needOrdAllocRegs`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The calculus over `CMS` -/

/-- **A step of the soft run that grows `re` and `bo`** of its `Gen` part. -/
abbrev RBS {α : Type} (m : CMS Map α) : Prop :=
  kurT (Map := Map) GenSf.g (fun _ => True) [] m (fun _ _ => True) (fun _ => [])

theorem kuLift_liftS : KULift (Map := Map) GenSf.g (fun m => liftS m) := by
  intro α P ri m Q ro h s x s' p e
  exact h s.g x s'.g p (liftS_run e).1

theorem rbs_bind {α β : Type} {m : CMS Map α} {f : α → CMS Map β} (hm : RBS m) (hf : ∀ a, RBS (f a)) :
    RBS (m >>= f) :=
  kur_bind hm hf

theorem rbs_pure {α : Type} (a : α) : RBS (pure a : CMS Map α) :=
  kur_pure (fun _ _ => trivial) fun _ => Nat.le_refl _

theorem rbs_fail {α : Type} : RBS (fun _ => Option.none : CMS Map α) := kur_fail

theorem rbs_ite {α : Type} (c : Prop) [Decidable c] {a b : CMS Map α} (ha : RBS a) (hb : RBS b) :
    RBS (if c then a else b) :=
  kur_ite c ha hb

/-- `withSoft` reads the state: a triple of every `k f` is one of `withSoft k`. -/
theorem kurs_withSoft {α : Type} {P : GenSf Map → Prop} {ri : List Nat} {Q : α → GenSf Map → Prop}
    {ro : α → List Nat} {k : (Nat → Bool) → CMS Map α} (h : ∀ f, kurT GenSf.g P ri (k f) Q ro) :
    kurT GenSf.g P ri (withSoft k) Q ro :=
  fun s x s' p e => h s.isSoft s x s' p e

theorem rbs_withSoft {α : Type} {k : (Nat → Bool) → CMS Map α} (h : ∀ f, RBS (k f)) : RBS (withSoft k) :=
  kurs_withSoft h

/-- A step that leaves the `Gen` part as it is. -/
theorem kurs_same {α : Type} {P : GenSf Map → Prop} {ri : List Nat} {Q : α → GenSf Map → Prop}
    {ro : α → List Nat} {m : CMS Map α} (h : ∀ s x s', m s = some (x, s') → s'.g = s.g)
    (hq : ∀ s x s', P s → m s = some (x, s') → Q x s')
    (hc : ∀ s x s', m s = some (x, s') → ∀ y, (ro x).count y ≤ ri.count y) :
    kurT GenSf.g P ri m Q ro := by
  intro s x s' p e
  have hg := h s x s' e
  refine ⟨by rw [hg]; exact Nat.le_refl _, by rw [hg]; exact Nat.le_refl _, fun y => ?_, hq s x s' p e⟩
  have := hc s x s' e y; omega

theorem rbs_same {α : Type} {m : CMS Map α} (h : ∀ s x s', m s = some (x, s') → s'.g = s.g) : RBS m :=
  kurs_same h (fun _ _ _ _ _ => trivial) fun _ _ _ _ _ => Nat.le_refl _

theorem rbs_get : RBS (get : CMS Map (GenSf Map)) :=
  rbs_same fun s x s' e => by cases e; rfl

theorem rbs_softAsk (o src : Nat) (ned : Need) : RBS (softAsk o src ned : CMS Map Unit) :=
  rbs_same fun s x s' e => by
    unfold softAsk at e
    split at e
    · cases e; rfl
    · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
      cases e; rfl

theorem rbs_softNew (o kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need) (sur : NeedOrd) (pro out : Nat)
    (aux : Option (Nat × Noun)) : RBS (softNew o kin b rin ned sur pro out aux : CMS Map Unit) :=
  rbs_same fun s x s' e => by cases e; rfl

theorem rbs_liftS {α : Type} {m : CM Map α} (h : RB (Map := Map) m) : RBS (liftS m) :=
  kuLift_liftS (kur_rb (P := fun _ => True) (Q := fun _ _ => True) h (fun _ _ => Nat.le_refl _)
    fun _ _ _ _ _ _ => trivial)

/-- **A step that grows `re` and `bo`** has every triple whose output is counted in its input. -/
theorem kurs_rb {α : Type} {P : GenSf Map → Prop} {ri : List Nat} {ro : α → List Nat} {m : CMS Map α}
    (h : RBS m) (hc : ∀ x y, (ro x).count y ≤ ri.count y) :
    kurT GenSf.g P ri m (fun _ _ => True) ro := by
  intro s x s' p e
  obtain ⟨l, b, -, -⟩ := h s x s' trivial e
  exact ⟨l, b, fun y => by have := hc x y; omega, trivial⟩

/-- A lifted step with a state-free count. -/
theorem kurs_ku {α : Type} {P : GenSf Map → Prop} {ri : List Nat} {ro : α → List Nat} {m : CM Map α}
    (h : KUC (Map := Map) ri m ro) : kurT GenSf.g P ri (liftS m) (fun _ _ => True) ro :=
  kur_conseq (kuLift_liftS (kur_ku (P := fun _ => True) (Q := fun _ _ => True) h fun _ _ _ _ _ _ => trivial))
    (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)

mutual
theorem rbs_walkLazyS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, RBS (f o s)) :
    ∀ (o : Nat) (l : Lazy S), RBS (walkLazyS f o l)
  | o, mk s fk bd => by
    unfold walkLazyS
    exact rbs_bind (hf o s) fun _ => rbs_ite _ (rbs_pure _)
      (rbs_bind (rbs_walkForksS hf fk) fun _ => rbs_walkBondsS hf bd)

theorem rbs_walkForksS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, RBS (f o s)) :
    ∀ (fk : List ((Nat × Lazy S) × (Nat × Lazy S))), RBS (walkForksS f fk)
  | [] => by unfold walkForksS; exact rbs_pure _
  | ((oy, y), (on, n)) :: rest => by
    unfold walkForksS
    exact rbs_bind (rbs_walkLazyS hf oy y) fun _ => rbs_bind (rbs_walkLazyS hf on n) fun _ =>
      rbs_walkForksS hf rest

theorem rbs_walkBondsS {f : Nat → Sure S → CMS Map Unit} (hf : ∀ o s, RBS (f o s)) :
    ∀ (bd : List (Nat × Lazy S)), RBS (walkBondsS f bd)
  | [] => by unfold walkBondsS; exact rbs_pure _
  | (o, l) :: rest => by
    unfold walkBondsS
    exact rbs_bind (rbs_walkLazyS hf o l) fun _ => rbs_walkBondsS hf rest
end

/-! ## The facts the induction rests on beyond `KUSteps` -/

/-- **The steps of the soft run's induction** that `KUSteps` does not hold: `+crash-need` of the
soft run (a field: its model is being changed by track L1, and this track does not unfold it),
`+fork` and `+fork-sure` (fresh registers), `+sect` (the fork of the two branches' trees), `+past`
of a fork and `+leap` (pure: they drop or move entries). -/
structure KUStepsS (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] : Prop where
  crash : ∀ (o : Nat) (a : Sum Nat Nat) (n : Need), RBS (crashNeedS (Map := Map) o a n)
  fork : ∀ (nex : NextL S) (rc : Nat), kurT (Map := Map) id (fun g => LL nex.laz g) (sarR nex.laz) (forkL nex rc)
    (fun x g => LL x.1.laz g ∧ LL x.2.laz g) (fun x => sarR x.1.laz ++ sarR x.2.laz)
  forkSure : ∀ (sur : Sure S) (o o0 o1 : Nat), KUC (Map := Map) (flattenNeed sur.ned) (forkSure sur o o0 o1)
    (fun x => flattenNeed x.1.ned ++ flattenNeed x.2.ned)
  sect : ∀ (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)),
    kurT (Map := Map) id (fun g => LL nex0.laz g ∧ LL nex1.laz g) (sarR nex0.laz ++ sarR nex1.laz)
      (sect nex0 nex1 o0 o1 rb cb cw) (fun x g => LL x.1 g) (fun x => sarR x.1)
  pastFork : ∀ (cod : Bell → Option Bool) (laz l : Lazy S) (nom : Nomm), pastFork cod laz nom = some l →
    (∀ y, (sarR l).count y ≤ (sarR laz).count y) ∧ ∀ g : Comp.Gen Map, LL laz g → LL l g
  leap : ∀ (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)), leap laz q r = some (some (rest, bys)) →
    (∀ y, (sarR rest ++ bys.flatMap sarR).count y ≤ (sarR laz).count y) ∧
      ∀ g : Comp.Gen Map, LL laz g → LL rest g ∧ ∀ b ∈ bys, LL b g

theorem rb_collapseHead (ned : Need) (there : Nat) : RB (Map := Map) (collapseHead ned there) := by
  unfold collapseHead
  split
  · exact rb_pure _
  · exact rb_bind rb_re fun _ => rb_pure _
  · exact rb_bind rb_re fun _ => rb_bind (rb_emit _) fun _ => rb_pure _
  · exact rb_bind (rb_emit _) fun _ => rb_pure _

/-! ## The soft steps -/

section steps
variable (Ss : KUStepsS S Map)
include Ss

theorem rbs_medeLoopS (o : Nat) : ∀ (som : Noun) (ned : Need), RBS (medeLoopS (Map := Map) o som ned)
  | _, Need.none => by simp only [medeLoopS]; exact rbs_pure _
  | som, Need.this r => by simp only [medeLoopS]; exact rbs_liftS (rb_addOps _ _)
  | Noun.atom n, Need.pair p q => by simp only [medeLoopS]; exact Ss.crash _ _ _
  | Noun.cell a b, Need.pair p q => by
    simp only [medeLoopS]
    exact rbs_bind (rbs_medeLoopS o a p) fun _ => rbs_medeLoopS o b q
  | Noun.atom n, Need.both r h t => by simp only [medeLoopS]; exact Ss.crash _ _ _
  | Noun.cell a b, Need.both r h t => by
    simp only [medeLoopS]
    exact rbs_bind (rbs_liftS (rb_addOps _ _)) fun _ => rbs_bind (rbs_medeLoopS o a h) fun _ =>
      rbs_medeLoopS o b t

theorem rbs_medeLS (th : Jmp) (som : Noun) (laz : Lazy S) : RBS (medeLS (Map := Map) th som laz) := by
  unfold medeLS
  refine rbs_bind (rbs_liftS (rb_emit _)) fun o => rbs_bind rbs_get fun s => rbs_ite _ (rbs_pure _) ?_
  exact rbs_bind (rbs_walkLazyS (fun o sur => rbs_bind (rbs_liftS (kuc_sure _)) fun ned =>
    rbs_medeLoopS Ss o som ned) _ _) fun _ => rbs_pure _

theorem rbs_collapseGateS (r o oLaz : Nat) (sur : Sure S) : RBS (collapseGateS (Map := Map) r o oLaz sur) := by
  unfold collapseGateS
  refine rbs_bind (rbs_liftS (kuc_sure _)) fun ned => ?_
  split
  · exact rbs_pure _
  · exact rbs_ite _ (rbs_pure _) (rbs_liftS (rb_bind (rb_ite _ (rb_pure _) (rb_proxy _ _)) fun _ => rb_addOps _ _))
  · exact rbs_bind (rbs_liftS (rb_ite _ (rb_pure _) (rb_proxy _ _))) fun _ => Ss.crash _ _ _

theorem rbs_collapseLazyAtomLS (nex : NextL S) : RBS (collapseLazyAtomLS (Map := Map) nex) := by
  unfold collapseLazyAtomLS
  refine rbs_ite _ rbs_fail (rbs_ite _ (rbs_pure _) ?_)
  refine rbs_bind (rbs_liftS (kuc_sure _)) fun nedSure => rbs_bind (rbs_liftS (rb_collapseHead _ _)) fun p => ?_
  obtain ⟨r, there⟩ := p
  exact rbs_bind rbs_get fun _ => rbs_ite _ (rbs_pure _)
    (rbs_bind (rbs_walkLazyS (fun _ _ => rbs_collapseGateS Ss _ _ _ _) _ _) fun _ => rbs_pure _)

end steps

/-- **`+kern` of the soft run**: its register is fresh. -/
theorem kurs_kernS {P : GenSf Map → Prop} (ri : List Nat) (o : Nat) (laz : Lazy S) :
    kurT GenSf.g P ri (kernS (Map := Map) o laz) (fun _ _ => True) (fun r => [r]) := by
  unfold kernS
  refine kur_bind (kurs_ku (ku_re ri)) fun r => ?_
  have hc : ∀ y, ([r] : List Nat).count y ≤ (ri ++ [r]).count y := fun y => by
    simp only [List.count_append]; omega
  refine kur_bind (kurs_rb (ro := fun _ => ri ++ [r]) rbs_get fun _ _ => Nat.le_refl _) fun s => ?_
  refine kur_ite _ (kur_pure (fun _ _ => trivial) hc) ?_
  refine kur_bind (kurs_rb (ro := fun _ => ri ++ [r]) (rbs_walkLazyS (fun oLaz sur => ?_) o laz)
    fun _ _ => Nat.le_refl _) fun _ => kur_pure (fun _ _ => trivial) hc
  refine rbs_bind (rbs_liftS (kuc_sure _)) fun ned => rbs_ite _ (rbs_pure _) ?_
  refine rbs_bind (rbs_ite _ (rbs_pure _) (rbs_liftS (rb_proxy _ _))) fun src => rbs_withSoft fun sf => ?_
  exact rbs_ite _ (rbs_softAsk _ _ _) (rbs_bind (rbs_liftS (kuc_kernLoop _ _ _)) fun _ => rbs_liftS (rb_addOps _ _))

/-- **`+kerf` of the soft run**: its register is fresh. -/
theorem kurs_kerfS {P : GenSf Map → Prop} (ri : List Nat) (nex : NextL S) :
    kurT GenSf.g P ri (kerfS (Map := Map) nex) (fun _ _ => True) (fun x => [x.2]) := by
  unfold kerfS
  refine kur_bind (kurs_rb (ro := fun _ => ri) (rbs_liftS (rb_emit _)) fun _ _ => Nat.le_refl _) fun o => ?_
  exact kur_bind (kurs_kernS ri o nex.laz) fun r =>
    kur_pure (fun _ _ => trivial) fun y => by simp

theorem rbs_kerfS (nex : NextL S) : RBS (kerfS (Map := Map) nex) :=
  kur_conseq (kurs_kerfS (P := fun _ => True) [] nex) (fun _ h => h) (fun _ _ h => h) (fun _ => Nat.le_refl _)
    fun _ _ => Nat.zero_le _

/-- **`+lazy-shut` of the soft run**: the lazy itself, or a fresh register. -/
theorem kurs_lazyShutS (o : Nat) (laz : Lazy S) :
    kurT GenSf.g (fun s => LL laz s.g) (sarR laz) (lazyShutS (Map := Map) o laz) (fun x s => LL x s.g)
      (fun x => sarR x) := by
  unfold lazyShutS
  refine kurs_withSoft fun sf => kur_ite _ (kur_pure (fun _ h => h) fun _ => Nat.le_refl _) ?_
  refine kur_bind (kurs_kernS (sarR laz) o laz) fun r => ?_
  refine kur_pure (fun s _ => ll_ofSure _ _) fun y => ?_
  rw [sarR_ofSure]; exact Nat.le_refl _

/-- **`+emit`**: its label is below the new `bo`. -/
theorem kur_emit (ri : List Nat) (b : Blob) :
    kurT (Map := Map) id (fun _ => True) ri (emit b) (fun o g => o < g.bo) (fun _ => ri) := by
  intro g o g' _ e
  obtain ⟨l, k⟩ := rb_emit b g o g' e
  obtain ⟨rfl, rfl⟩ := emit_lab e
  exact ⟨l, k, fun y => Nat.le_add_right _ _, by simp [Gen.emitted]⟩

theorem kurs_emit (ri : List Nat) (b : Blob) :
    kurT GenSf.g (fun _ => True) ri (liftS (emit (Map := Map) b)) (fun o s => o < s.g.bo) (fun _ => ri) :=
  kuLift_liftS (kur_emit ri b)

/-- A lazy with one bond, at a label below `bo`, to a lazy with no entry. -/
theorem lg_bond1 {o : Nat} {s : Sure S} {th : Jmp} {g : Comp.Gen Map} (h : o < g.bo) :
    LG (CGoalL.next (mk Sure.bunt [] [(o, ofSure s)]) th) g := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · simp only [entries, bondEntries, forkEntries, entries_ofSure, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [ofSure]
  · simp only [entries, bondEntries, forkEntries, entries_ofSure, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; exact h

theorem sarR_bond1 (o : Nat) (s : Sure S) : sarR (mk Sure.bunt [] [(o, ofSure s)]) = flattenNeed s.ned := by
  rw [sarR_mk, regsL_bond_cons, sarR_ofSure]
  simp [bondEntries, forkEntries, regsL, Sure.bunt, flattenNeed]

theorem count_sure_le (l : Lazy S) (y : Nat) : (flattenNeed l.sure.ned).count y ≤ (sarR l).count y := by
  simp only [sarR, List.count_append]; omega

/-- **`+soft-bond`**: the sure need of the lazy under one new bond. -/
theorem kurs_softBond (nex : NextL S) (region : List Nat) :
    kurT GenSf.g (fun _ => True) (sarR nex.laz) (softBond (Map := Map) nex region) (fun x s => LG x.goal s.g)
      (fun x => sarR x.laz) := by
  unfold softBond
  refine kur_bind (kurs_rb (ro := fun _ => sarR nex.laz) (rbs_liftS (rb_emit _)) fun _ _ => Nat.le_refl _) fun l => ?_
  refine kur_bind (kurs_emit _ _) fun o => ?_
  have up : ∀ s s' : GenSf Map, s.g.bo ≤ s'.g.bo → o < s.g.bo → o < s'.g.bo := fun _ _ k h => Nat.lt_of_lt_of_le h k
  refine kur_bind (kur_conseq (kur_frame (kurs_rb (P := fun _ => True) (ro := fun _ => sarR nex.laz)
    (rbs_liftS (rb_emit _)) fun _ _ => Nat.le_refl _) [] (F := fun s => o < s.g.bo) up)
    (ro' := fun _ => sarR nex.laz) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h.2) (fun y => by simp)
    (fun _ _ => by simp)) fun h => ?_
  refine kur_bind (kur_conseq (kur_frame (kurs_rb (P := fun _ => True) (ro := fun _ => sarR nex.laz)
    (rbs_liftS (rb_setTag _ _)) fun _ _ => Nat.le_refl _) [] (F := fun s => o < s.g.bo) up)
    (ro' := fun _ => sarR nex.laz) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h.2) (fun y => by simp)
    (fun _ _ => by simp)) fun _ => ?_
  refine kurs_same (fun s x s' e => ?_) (fun s x s' p e => ?_) (fun s x s' e y => ?_)
  · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; rfl
  · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; exact lg_bond1 p
  · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    show (sarR (mk Sure.bunt [] [(o, ofSure nex.laz.sure)])).count y ≤ _
    rw [sarR_bond1]; exact count_sure_le _ _

/-- **`+need-ord-alloc-regs`**: its registers are fresh and distinct. -/
theorem kus_needOrdAllocRegs : ∀ (bNed : NeedOrd),
    KUC (Map := Map) [] (needOrdAllocRegs bNed) (fun x => flattenNeed x)
  | NeedOrd.none => by
    unfold needOrdAllocRegs; exact ku_pure fun y => by simp [flattenNeed]
  | NeedOrd.this => by
    unfold needOrdAllocRegs
    exact ku_bind (ku_re []) fun r => ku_pure fun y => by simp [flattenNeed]
  | NeedOrd.pair p q => by
    unfold needOrdAllocRegs
    refine ku_bind (kus_needOrdAllocRegs p) fun h => ?_
    refine ku_bind (ku_mono (kus_frame (flattenNeed h) (kus_needOrdAllocRegs q)) (fun y => by simp)
      (fun _ _ => Nat.le_refl _)) fun t => ?_
    exact ku_ite _ ku_fail (ku_pure fun y => by simp [flattenNeed, List.count_append]; omega)
  | NeedOrd.both p q => by
    unfold needOrdAllocRegs
    refine ku_bind (ku_re []) fun r => ?_
    refine ku_bind (kus_frame ([] ++ [r]) (kus_needOrdAllocRegs p)) fun h => ?_
    refine ku_bind (ku_mono (kus_frame (flattenNeed h ++ ([] ++ [r])) (kus_needOrdAllocRegs q)) (fun y => by simp)
      (fun _ _ => Nat.le_refl _)) fun t => ?_
    exact ku_ite _ ku_fail (ku_pure fun y => by simp [flattenNeed, List.count_append, List.count_cons]; omega)
