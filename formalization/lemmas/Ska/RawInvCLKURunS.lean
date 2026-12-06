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

/-- **A lifted step that grows `re` and `bo`** (over any lift; `RBS` at `liftS`). -/
theorem rbs_liftS {σ α : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    (hl : KULift π lf) {m : CM Map α} (h : RB (Map := Map) m) :
    kurT π (fun _ => True) [] (lf m) (fun _ _ => True) (fun _ => []) :=
  hl (kur_rb (P := fun _ => True) (Q := fun _ _ => True) h (fun _ _ => Nat.le_refl _)
    fun _ _ _ _ _ _ => trivial)

/-- **A step that grows `re` and `bo`** (over any projection) has every triple whose output is
counted in its input. -/
theorem kurs_rb {σ α : Type} {π : σ → Comp.Gen Map} {P : σ → Prop} {ri : List Nat} {ro : α → List Nat}
    {m : StateT σ Option α} (h : kurT π (fun _ => True) [] m (fun _ _ => True) (fun _ => []))
    (hc : ∀ x y, (ro x).count y ≤ ri.count y) :
    kurT π P ri m (fun _ _ => True) ro := by
  intro s x s' p e
  obtain ⟨l, b, -, -⟩ := h s x s' trivial e
  exact ⟨l, b, fun y => by have := hc x y; omega, trivial⟩

/-- A lifted step with a state-free count (over any lift). -/
theorem kurs_ku {σ α : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    (hl : KULift π lf) {P : σ → Prop} {ri : List Nat} {ro : α → List Nat} {m : CM Map α}
    (h : KUC (Map := Map) ri m ro) : kurT π P ri (lf m) (fun _ _ => True) ro :=
  kur_conseq (hl (kur_ku (P := fun _ => True) (Q := fun _ _ => True) h fun _ _ _ _ _ _ => trivial))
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
  | som, Need.this r => by simp only [medeLoopS]; exact rbs_liftS kuLift_liftS (rb_addOps _ _)
  | Noun.atom n, Need.pair p q => by simp only [medeLoopS]; exact Ss.crash _ _ _
  | Noun.cell a b, Need.pair p q => by
    simp only [medeLoopS]
    exact rbs_bind (rbs_medeLoopS o a p) fun _ => rbs_medeLoopS o b q
  | Noun.atom n, Need.both r h t => by simp only [medeLoopS]; exact Ss.crash _ _ _
  | Noun.cell a b, Need.both r h t => by
    simp only [medeLoopS]
    exact rbs_bind (rbs_liftS kuLift_liftS (rb_addOps _ _)) fun _ => rbs_bind (rbs_medeLoopS o a h) fun _ =>
      rbs_medeLoopS o b t

theorem rbs_medeLS (th : Jmp) (som : Noun) (laz : Lazy S) : RBS (medeLS (Map := Map) th som laz) := by
  unfold medeLS
  refine rbs_bind (rbs_liftS kuLift_liftS (rb_emit _)) fun o => rbs_bind rbs_get fun s => rbs_ite _ (rbs_pure _) ?_
  exact rbs_bind (rbs_walkLazyS (fun o sur => rbs_bind (rbs_liftS kuLift_liftS (kuc_sure _)) fun ned =>
    rbs_medeLoopS Ss o som ned) _ _) fun _ => rbs_pure _

theorem rbs_collapseGateS (r o oLaz : Nat) (sur : Sure S) : RBS (collapseGateS (Map := Map) r o oLaz sur) := by
  unfold collapseGateS
  refine rbs_bind (rbs_liftS kuLift_liftS (kuc_sure _)) fun ned => ?_
  split
  · exact rbs_pure _
  · exact rbs_ite _ (rbs_pure _) (rbs_liftS kuLift_liftS (rb_bind (rb_ite _ (rb_pure _) (rb_proxy _ _)) fun _ => rb_addOps _ _))
  · exact rbs_bind (rbs_liftS kuLift_liftS (rb_ite _ (rb_pure _) (rb_proxy _ _))) fun _ => Ss.crash _ _ _

theorem rbs_collapseLazyAtomLS (nex : NextL S) : RBS (collapseLazyAtomLS (Map := Map) nex) := by
  unfold collapseLazyAtomLS
  refine rbs_ite _ rbs_fail (rbs_ite _ (rbs_pure _) ?_)
  refine rbs_bind (rbs_liftS kuLift_liftS (kuc_sure _)) fun nedSure => rbs_bind (rbs_liftS kuLift_liftS (rb_collapseHead _ _)) fun p => ?_
  obtain ⟨r, there⟩ := p
  exact rbs_bind rbs_get fun _ => rbs_ite _ (rbs_pure _)
    (rbs_bind (rbs_walkLazyS (fun _ _ => rbs_collapseGateS Ss _ _ _ _) _ _) fun _ => rbs_pure _)

end steps

/-- **`+kern` of the soft run**: its register is fresh. -/
theorem kurs_kernS {P : GenSf Map → Prop} (ri : List Nat) (o : Nat) (laz : Lazy S) :
    kurT GenSf.g P ri (kernS (Map := Map) o laz) (fun _ _ => True) (fun r => [r]) := by
  unfold kernS
  refine kur_bind (kurs_ku kuLift_liftS (ku_re ri)) fun r => ?_
  have hc : ∀ y, ([r] : List Nat).count y ≤ (ri ++ [r]).count y := fun y => by
    simp only [List.count_append]; omega
  refine kur_bind (kurs_rb (ro := fun _ => ri ++ [r]) rbs_get fun _ _ => Nat.le_refl _) fun s => ?_
  refine kur_ite _ (kur_pure (fun _ _ => trivial) hc) ?_
  refine kur_bind (kurs_rb (ro := fun _ => ri ++ [r]) (rbs_walkLazyS (fun oLaz sur => ?_) o laz)
    fun _ _ => Nat.le_refl _) fun _ => kur_pure (fun _ _ => trivial) hc
  refine rbs_bind (rbs_liftS kuLift_liftS (kuc_sure _)) fun ned => rbs_ite _ (rbs_pure _) ?_
  refine rbs_bind (rbs_ite _ (rbs_pure _) (rbs_liftS kuLift_liftS (rb_proxy _ _))) fun src => rbs_withSoft fun sf => ?_
  exact rbs_ite _ (rbs_softAsk _ _ _) (rbs_bind (rbs_liftS kuLift_liftS (kuc_kernLoop _ _ _)) fun _ => rbs_liftS kuLift_liftS (rb_addOps _ _))

/-- **`+kerf` of the soft run**: its register is fresh. -/
theorem kurs_kerfS {P : GenSf Map → Prop} (ri : List Nat) (nex : NextL S) :
    kurT GenSf.g P ri (kerfS (Map := Map) nex) (fun _ _ => True) (fun x => [x.2]) := by
  unfold kerfS
  refine kur_bind (kurs_rb (ro := fun _ => ri) (rbs_liftS kuLift_liftS (rb_emit _)) fun _ _ => Nat.le_refl _) fun o => ?_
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

/-- A lazy with one bond, at a label below `bo`, to a lazy with `LL` (`+soft-bond`, `+lazy-bound`). -/
theorem ll_bond1 {o : Nat} {l : Lazy S} {g : Comp.Gen Map} (h : o < g.bo) (hl : LL l g) :
    LL (mk Sure.bunt [] [(o, l)]) g := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · simp only [entries, bondEntries, forkEntries, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · simp
    · exact hl.1 (0, l) (List.mem_cons_self ..)
    · exact hl.1 e (List.mem_cons_of_mem _ he)
  · simp only [entries, bondEntries, forkEntries, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons] at he
    rcases he with rfl | he
    · exact h
    · exact hl.2 e he

theorem sarR_bond1 (o : Nat) (l : Lazy S) : sarR (mk Sure.bunt [] [(o, l)]) = sarR l := by
  rw [sarR_mk, regsL_bond_cons]
  simp [bondEntries, forkEntries, regsL, Sure.bunt, flattenNeed]

theorem count_sure_le (l : Lazy S) (y : Nat) : (flattenNeed l.sure.ned).count y ≤ (sarR l).count y := by
  simp only [sarR, List.count_append]; omega

/-- **`+soft-bond`**: the sure need of the lazy under one new bond. -/
theorem kurs_softBond (nex : NextL S) (region : List Nat) :
    kurT GenSf.g (fun _ => True) (sarR nex.laz) (softBond (Map := Map) nex region) (fun x s => LG x.goal s.g)
      (fun x => sarR x.laz) := by
  unfold softBond
  refine kur_bind (kurs_rb (ro := fun _ => sarR nex.laz) (rbs_liftS kuLift_liftS (rb_emit _)) fun _ _ => Nat.le_refl _) fun l => ?_
  refine kur_bind (kurs_emit _ _) fun o => ?_
  have up : ∀ s s' : GenSf Map, s.g.bo ≤ s'.g.bo → o < s.g.bo → o < s'.g.bo := fun _ _ k h => Nat.lt_of_lt_of_le h k
  refine kur_bind (kur_conseq (kur_frame (kurs_rb (P := fun _ => True) (ro := fun _ => sarR nex.laz)
    (rbs_liftS kuLift_liftS (rb_emit _)) fun _ _ => Nat.le_refl _) [] (F := fun s => o < s.g.bo) up)
    (ro' := fun _ => sarR nex.laz) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h.2) (fun y => by simp)
    (fun _ _ => by simp)) fun h => ?_
  refine kur_bind (kur_conseq (kur_frame (kurs_rb (P := fun _ => True) (ro := fun _ => sarR nex.laz)
    (rbs_liftS kuLift_liftS (rb_setTag _ _)) fun _ _ => Nat.le_refl _) [] (F := fun s => o < s.g.bo) up)
    (ro' := fun _ => sarR nex.laz) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h.2) (fun y => by simp)
    (fun _ _ => by simp)) fun _ => ?_
  refine kurs_same (fun s x s' e => ?_) (fun s x s' p e => ?_) (fun s x s' e y => ?_)
  · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; rfl
  · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; exact ll_bond1 p (ll_ofSure _ _)
  · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    show (sarR (mk Sure.bunt [] [(o, ofSure nex.laz.sure)])).count y ≤ _
    rw [sarR_bond1, sarR_ofSure]; exact count_sure_le _ _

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

/-! ## Frames and the trees `%6` builds -/

/-- A fact of the state that every growth of `bo` keeps. -/
abbrev BoMono {σ : Type} (π : σ → Comp.Gen Map) (F : σ → Prop) : Prop :=
  ∀ s s' : σ, (π s).bo ≤ (π s').bo → F s → F s'

theorem boMono_ll {σ : Type} {π : σ → Comp.Gen Map} (l : Lazy S) : BoMono π fun s => LL l (π s) :=
  fun _ _ k h => kur_ll_up _ _ k h

theorem boMono_lg {σ : Type} {π : σ → Comp.Gen Map} (goal : CGoalL S) : BoMono π fun s => LG goal (π s) :=
  fun _ _ k h => kum_lg_up h k

/-- **A step that grows `re` and `bo` keeps every `BoMono` fact and the count** (over any projection). -/
theorem kurs_rbF {σ α : Type} {π : σ → Comp.Gen Map} {F : σ → Prop} (hF : BoMono π F) {m : StateT σ Option α}
    (h : kurT π (fun _ => True) [] m (fun _ _ => True) (fun _ => [])) (ri : List Nat) :
    kurT π F ri m (fun _ s => F s) (fun _ => ri) := by
  intro s x s' p e
  obtain ⟨l, b, -, -⟩ := h s x s' trivial e
  exact ⟨l, b, fun y => Nat.le_add_right _ _, hF s s' b p⟩

/-- **A lifted step with a count keeps every `BoMono` fact** (over any lift). -/
theorem kurs_kuF {σ α : Type} {π : σ → Comp.Gen Map} {lf : ∀ {α : Type}, CM Map α → StateT σ Option α}
    (hl : KULift π lf) {F : σ → Prop} (hF : BoMono π F) {m : CM Map α} {ri : List Nat}
    {ro : α → List Nat} (h : KUC (Map := Map) ri m ro) : kurT π F ri (lf m) (fun _ s => F s) ro := by
  intro s x s' p e
  obtain ⟨l, b, c, -⟩ := hl (kur_ku (P := fun _ => True) (Q := fun _ _ => True) h
    fun _ _ _ _ _ _ => trivial) s x s' trivial e
  exact ⟨l, b, c, hF s s' b p⟩

theorem rb_idM : RB (Map := Map) (idM : CM Map Nat) := fun g x g' e => by
  cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem rb_getCond : RB (Map := Map) (getCond : CM Map (Map (Nat × List Nat))) := fun g x g' e => by
  cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem rb_liftO {α : Type} (x : Option α) : RB (Map := Map) (liftO x : CM Map α) := fun g a g' e => by
  unfold liftO at e
  obtain ⟨b, -, e⟩ := Option.map_eq_some_iff.mp e
  cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- The fork of two lazies (the tree of `+sect` and of `%6` for `%pick`) has `LL`. -/
theorem ll_fork1 {y n : Nat} {l0 l1 : Lazy S} {g : Comp.Gen Map} (hy : y < g.bo) (hn : n < g.bo) (h0 : LL l0 g)
    (h1 : LL l1 g) : LL (mk Sure.bunt [((y, l0), (n, l1))] []) g := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · simp only [entries, bondEntries, forkEntries, List.nil_append, List.append_nil, List.cons_append,
      List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | rfl | he
    · simp
    · exact h0.1 (0, l0) (List.mem_cons_self ..)
    · exact h0.1 _ (List.mem_cons_of_mem _ he)
    · exact h1.1 (0, l1) (List.mem_cons_self ..)
    · exact h1.1 _ (List.mem_cons_of_mem _ he)
  · simp only [entries, bondEntries, forkEntries, List.nil_append, List.append_nil, List.cons_append,
      List.mem_cons, List.mem_append] at he
    rcases he with rfl | he | rfl | he
    · exact hy
    · exact h0.2 _ he
    · exact hn
    · exact h1.2 _ he

/-- **`+past` of a fork** (through `liftO`). -/
theorem kur_pastFork (Ss : KUStepsS S Map) (cod : Bell → Option Bool) (laz : Lazy S) (nom : Nomm) :
    kurT (Map := Map) id (fun g => LL laz g) (sarR laz) (liftO (pastFork cod laz nom)) (fun x g => LL x g)
      (fun x => sarR x) := by
  intro g x g' p e
  unfold liftO at e
  obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨hc, hL⟩ := Ss.pastFork cod laz l nom hl
  exact ⟨Nat.le_refl _, Nat.le_refl _, fun y => Nat.le_trans (hc y) (Nat.le_add_right _ _), hL _ p⟩

/-- **The tail of `%6` for `%pick`** (`finS`): `+copy`, or a hop, `+lazy-shut` and `+copy`. -/
theorem kurs_finS (St : KUSteps S Map) (nexCond : NextL S) (lazy : Lazy S) :
    kurT GenSf.g (fun s => LL nexCond.laz s.g ∧ LL lazy s.g) (sarR nexCond.laz ++ sarR lazy) (finS (Map := Map) nexCond lazy)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) := by
  unfold finS
  refine kurs_withSoft fun sf => kur_ite _ (kuLift_liftS (kur_copyL St nexCond lazy)) ?_
  refine kur_bind (kurs_rbF (fun s s' k h => ⟨boMono_ll _ s s' k h.1, boMono_ll _ s s' k h.2⟩)
    (rbs_liftS kuLift_liftS (rb_emit _)) _) fun o => ?_
  refine kur_bind (kur_conseq (kur_frame (kurs_lazyShutS o lazy) (sarR nexCond.laz)
    (F := fun s => LL nexCond.laz s.g) (boMono_ll _)) (fun _ h => ⟨h.2, h.1⟩) (fun _ _ h => h)
    (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun lazy' => ?_
  exact kur_conseq (kuLift_liftS (Map := Map) (kur_copyL St (⟨nexCond.laz, jmp0 o⟩ : NextL S) lazy'))
    (fun _ h => ⟨h.2, h.1⟩) (fun _ _ h => h) (fun y => by dsimp only; simp only [List.count_append]; omega)
    (fun _ _ => Nat.le_refl _)

/-! ## The case `%6` for a goal `%next` -/

/-- **`+fork` then `+sect`** (`sixNextForkCS`): the goal's tree forked on the test's fresh register,
each branch run on its half, the halves' results under one fork, `+past`, `+lazy-shut`, the test
run for `rCond`, `+copy`. -/
theorem kurs_sixNextFork (St : KUSteps S Map) (Ss : KUStepsS S Map) (cod : Bell → Option Bool)
    {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)} (hp : kurR (Map := Map) GenSf.g rp)
    (hq : kurR (Map := Map) GenSf.g rq) (hr : kurR (Map := Map) GenSf.g rr) (p : Nomm) (laz : Lazy S) (th : Jmp)
    (region : List Nat) :
    kurT GenSf.g (fun s => LL laz s.g) (sarR laz) (sixNextForkCS cod rp rq rr p laz th region)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) := by
  unfold sixNextForkCS
  refine kur_bind (kurs_kuF kuLift_liftS (boMono_ll laz) (ku_re (sarR laz))) fun rCond => ?_
  refine kur_bind (kur_conseq (kur_frame (kuLift_liftS (Ss.fork ⟨laz, th⟩ rCond)) [rCond]
    (F := fun _ => True) (fun _ _ _ _ => trivial)) (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1)
    (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun gg => ?_
  rcases gg with ⟨g0, g1⟩
  have F01 : BoMono (Map := Map) GenSf.g fun s => LL g0.laz s.g ∧ LL g1.laz s.g :=
    fun s s' k h => ⟨boMono_ll _ s s' k h.1, boMono_ll _ s s' k h.2⟩
  refine kur_bind (kurs_rbF F01 (rbs_liftS kuLift_liftS rb_idM) _) fun rid => ?_
  refine kur_bind (kurs_rbF F01 (rbs_liftS kuLift_liftS rb_getCond) _) fun cb => ?_
  refine kur_bind (kur_conseq (kur_frame (hr (CGoalL.next g1.laz g1.th) (rid :: region)) (sarR g0.laz ++ [rCond])
    (F := fun s => LL g0.laz s.g) (boMono_ll _)) (fun _ h => ⟨h.2, h.1⟩) (fun _ _ h => h)
    (fun y => by simp only [sarG_next, List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun nex1 => ?_
  refine kur_bind (kurs_rbF (fun s s' k h => ⟨boMono_lg _ s s' k h.1, boMono_ll _ s s' k h.2⟩)
    (rbs_liftS kuLift_liftS rb_getCond) _) fun cw => ?_
  refine kur_bind (kur_conseq (kur_frame (hq (CGoalL.next g0.laz g0.th) (rid :: region)) (sarR nex1.laz ++ [rCond])
    (F := fun s => LL nex1.laz s.g) (boMono_ll _)) (fun _ h => ⟨h.2, h.1⟩) (fun _ _ h => h)
    (fun y => by simp only [sarG_next, List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun nex0 => ?_
  refine kur_bind (kur_conseq (kur_frame (kuLift_liftS (Ss.sect nex0 nex1 g0.th.there g1.th.there (rid :: region)
    cb cw)) [rCond] (F := fun _ => True) (fun _ _ _ _ => trivial)) (fun _ h => ⟨⟨h.1, h.2⟩, trivial⟩)
    (fun _ _ h => h.1) (fun y => by simp only [List.count_append]; omega) (fun _ _ => Nat.le_refl _)) fun t => ?_
  rcases t with ⟨lazy, yes, nuh⟩
  refine kur_bind (kur_conseq (kur_frame (kuLift_liftS (kur_pastFork Ss cod lazy p)) [rCond]
    (F := fun _ => True) (fun _ _ _ _ => trivial)) (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1)
    (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun lazy1 => ?_
  refine kur_bind (kurs_rbF (boMono_ll lazy1) (rbs_liftS kuLift_liftS (rb_emit _)) _) fun o => ?_
  refine kur_bind (kur_conseq (kur_frame (kurs_lazyShutS o lazy1) [rCond] (F := fun _ => True)
    (fun _ _ _ _ => trivial)) (fun _ h => ⟨h, trivial⟩) (fun _ _ h => h.1) (fun _ => Nat.le_refl _)
    (fun _ _ => Nat.le_refl _)) fun lazy2 => ?_
  refine kur_bind (kur_conseq (kur_frame (hp (CGoalL.next (ofSure ⟨Need.this rCond, HoonSet.empty⟩) (jmp0 o)) region)
    (sarR lazy2) (F := fun s => LL lazy2 s.g) (boMono_ll _)) (fun s h => ⟨lg_ofSure _ _ _, h⟩) (fun _ _ h => h)
    (fun y => by rw [sarG_next, sarR_ofSure]; simp only [flattenNeed, List.count_append]; omega)
    (fun _ _ => Nat.le_refl _)) fun nexCond => ?_
  exact kuLift_liftS (kur_copyL St nexCond lazy2)

theorem rb_oo : RB (Map := Map) (oo : CM Map Nat) := fun g x g' e => by
  cases e; exact ⟨Nat.le_refl _, Nat.le_succ _⟩

/-- **`+fork-sure` then `+sect`** (`sixNextSimpleCS`): the sure need forked, each branch run on its
half, the halves' results under one fork, `+past`, the test run for `%pick`, the tail `finS`. -/
theorem kurs_sixNextSimple (St : KUSteps S Map) (Ss : KUStepsS S Map) (cod : Bell → Option Bool)
    {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)} (hp : kurR (Map := Map) GenSf.g rp)
    (hq : kurR (Map := Map) GenSf.g rq) (hr : kurR (Map := Map) GenSf.g rr) (p : Nomm) (laz : Lazy S) (th : Jmp)
    (region : List Nat) :
    kurT GenSf.g (fun s => LL laz s.g) (sarR laz) (sixNextSimpleCS cod rp rq rr p laz th region)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz) := by
  unfold sixNextSimpleCS
  refine kur_bind (kurs_rbF (boMono_ll laz) (rbs_liftS kuLift_liftS rb_oo) _) fun o0 => ?_
  refine kur_bind (kurs_rbF (boMono_ll laz) (rbs_liftS kuLift_liftS rb_oo) _) fun o1 => ?_
  refine kur_bind (kurs_kuF kuLift_liftS (boMono_ll laz) (ku_mono (Ss.forkSure laz.sure th.there o0 o1) (count_sure_le laz)
    (fun _ _ => Nat.le_refl _))) fun ss => ?_
  rcases ss with ⟨s0, s1⟩
  refine kur_bind (kurs_rbF (boMono_ll laz) (rbs_liftS kuLift_liftS rb_idM) _) fun rid => ?_
  refine kur_bind (kurs_rbF (boMono_ll laz) (rbs_liftS kuLift_liftS rb_getCond) _) fun cb => ?_
  refine kur_bind (kur_conseq (kur_frame (hr (CGoalL.next (ofSure s1) (jmp0 o1)) (rid :: region)) (flattenNeed s0.ned)
    (F := fun _ => True) (fun _ _ _ _ => trivial)) (fun _ _ => ⟨lg_ofSure _ _ _, trivial⟩) (fun _ _ h => h.1)
    (fun y => by rw [sarG_next, sarR_ofSure]; dsimp only; simp only [List.count_append]; omega)
    (fun _ _ => Nat.le_refl _)) fun nex1 => ?_
  refine kur_bind (kurs_rbF (boMono_lg _) (rbs_liftS kuLift_liftS rb_getCond) _) fun cw => ?_
  refine kur_bind (kur_conseq (kur_frame (hq (CGoalL.next (ofSure s0) (jmp0 o0)) (rid :: region)) (sarR nex1.laz)
    (F := fun s => LL nex1.laz s.g) (boMono_ll _)) (fun _ h => ⟨lg_ofSure _ _ _, h⟩) (fun _ _ h => h)
    (fun y => by rw [sarG_next, sarR_ofSure]; simp only [List.count_append]; omega)
    (fun _ _ => Nat.le_refl _)) fun nex0 => ?_
  refine kur_bind (kuLift_liftS (Ss.sect nex0 nex1 o0 o1 (rid :: region) cb cw)) fun t => ?_
  rcases t with ⟨lazy, yes, nuh⟩
  refine kur_bind (kuLift_liftS (kur_pastFork Ss cod lazy p)) fun lazy1 => ?_
  refine kur_bind (kur_conseq (kur_frame (hp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region) (sarR lazy1)
    (F := fun s => LL lazy1 s.g) (boMono_ll _)) (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h)
    (fun y => by simp [sarG]) (fun _ _ => Nat.le_refl _)) fun nexCond => ?_
  exact kurs_finS St nexCond lazy1

/-- **`+copy` of each lazy of `bys`, in order.** -/
theorem kur_copyAll (St : KUSteps S Map) : ∀ (bys : List (Lazy S)) (nex : NextL S),
    kurT (Map := Map) id (fun g => LG nex.goal g ∧ ∀ b ∈ bys, LL b g) (sarR nex.laz ++ bys.flatMap sarR)
      (copyAll nex bys) (fun x g => LG x.goal g) (fun x => sarR x.laz)
  | [], nex => by
    unfold copyAll; exact kur_pure (fun g h => h.1) (fun y => by simp)
  | b :: rest, nex => by
    unfold copyAll
    refine kur_bind (kur_conseq (kur_frame (kur_copyL St nex b) (rest.flatMap sarR)
      (F := fun g => ∀ b ∈ rest, LL b g) (fun g g' k h b hb => kur_ll_up _ _ k (h b hb)))
      (fun g h => ⟨⟨h.1, h.2 b (List.mem_cons_self ..)⟩, fun b' hb' => h.2 b' (List.mem_cons_of_mem _ hb')⟩)
      (fun _ _ h => h) (fun y => by simp only [List.flatMap_cons, List.count_append]; omega)
      (fun _ _ => Nat.le_refl _)) fun nex' => ?_
    exact kur_copyAll St rest nex'

/-- **The case `%6` for a goal `%next`** (`sixNextLCS`, by its fuel): `+leap` and `+copy`, or the
goal's tree through `+kerf`, or `+fork` and `+sect`, or `+fork-sure` and `+sect`. -/
theorem kurs_sixNext (St : KUSteps S Map) (Ss : KUStepsS S Map) (cod : Bell → Option Bool)
    (snd : Nomm → NeedOrd → Bool) {rp rq rr : CGoalL S → List Nat → CMS Map (NextL S)}
    (hp : kurR (Map := Map) GenSf.g rp) (hq : kurR (Map := Map) GenSf.g rq) (hr : kurR (Map := Map) GenSf.g rr)
    (p q r : Nomm) : ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat),
    kurT GenSf.g (fun s => LL laz s.g) (sarR laz) (sixNextLCS cod snd rp rq rr p q r fuel laz th region)
      (fun x s => LG x.goal s.g) (fun x => sarR x.laz)
  | 0, laz, th, region => by unfold sixNextLCS; exact kur_fail
  | fuel + 1, laz, th, region => by
    unfold sixNextLCS
    split
    · exact kur_fail
    · rename_i rest bys hl
      obtain ⟨hc, hll⟩ := Ss.leap laz rest q r bys hl
      refine kur_bind (kur_conseq (kur_frame (kurs_sixNext St Ss cod snd hp hq hr p q r fuel rest th region)
        (bys.flatMap sarR) (F := fun s => ∀ b ∈ bys, LL b s.g)
        (fun s s' k h b hb => kur_ll_up _ _ k (h b hb))) (fun s h => hll _ h) (fun _ _ h => h)
        (fun y => hc y) (fun _ _ => Nat.le_refl _)) fun nex => ?_
      exact kuLift_liftS (kur_copyAll St bys nex)
    · split
      · refine kurs_withSoft fun sf => kur_ite _ ?_ (kurs_sixNextFork St Ss cod hp hq hr p laz th region)
        refine kur_bind (kurs_kerfS (P := fun s => LL laz s.g) (sarR laz) ⟨laz, th⟩) fun x => ?_
        rcases x with ⟨out, pro⟩
        exact kur_conseq (kurs_sixNext St Ss cod snd hp hq hr p q r fuel _ (jmp0 out) region)
          (fun _ _ => ll_ofSure _ _) (fun _ _ h => h) (fun y => by rw [sarR_ofSure]; simp [flattenNeed])
          (fun _ _ => Nat.le_refl _)
      · exact kurs_sixNextSimple St Ss cod hp hq hr p laz th region

#check @kuLift_liftS
#check @rbs_walkLazyS
#check @kurs_rb
#check @kurs_ku
#check @kurs_same
#check @kurs_withSoft
#check @rbs_medeLS
#check @rbs_collapseLazyAtomLS
#check @kurs_kernS
#check @kurs_kerfS
#check @kurs_lazyShutS
#check @kurs_softBond
#check @kus_needOrdAllocRegs
#check @kurs_rbF
#check @kurs_kuF
#check @ll_fork1
#check @kur_pastFork
#check @kurs_finS
#check @kurs_sixNextFork
#check @kurs_sixNextSimple
#check @kur_copyAll
#check @kurs_sixNext
#check @KUStepsS
#print axioms kurs_sixNext
#print axioms kurs_finS
#print axioms kurs_softBond
#print axioms kus_needOrdAllocRegs

end Raw
end SkaModel
end Formalization
