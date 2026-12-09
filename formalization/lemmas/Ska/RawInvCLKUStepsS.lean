import lemmas.Ska.RawInvCLKURunCases

/-!
# The fields of `KUStepsS` (track O22)

README Gaps 14.  The step facts `kurs_run` (`RawInvCLKURunCases.lean`) rests on beyond `KUSteps`,
proved from the Hoon's text as the model has it (O21's questions, answered by the author's reading):

* `+fork-sure` (`kus_forkSure`): both halves' registers are fresh from `re` (`+fork-need` takes
  `r-0`, `r-1` from `re` at each `%this` and `%both`), so the count holds from no register at all.
* `+sect` (`kur_sect`): its tree is the two branch results' trees under one fork at two fresh
  labels; its threading (`+sect`'s `rep`s) only takes join parameters from `re` and keeps `bo`.
* `+past` of a fork (`pastFork_count_ll`): each fork entry's kid goes under one bond at the same
  label; no register is added.
* `+leap` (`leap_count_ll`, track O24): `+need-cut` splits the need's registers (`needCut_regs`),
  `+need-from` keeps them, `+lazy-prune` drops entries, every node keeps its labels.  Since track
  O28 it is `Compiler.leap_keeps` (over any `S`) read in this vocabulary by the bridges
  `lregs_count` and `lkeys_iff`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `+fork-sure` -/

theorem rb_emir (o : Nat) (b : Blob) : RB (Map := Map) (emir o b) := fun g x g' e => by
  unfold emir at e
  cases e
  split <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **The loop of `+fork-need`**: every register of both halves is fresh. -/
theorem kus_forkNeedGo : ∀ (ned : Need),
    KUC (Map := Map) [] (forkNeedGo ned) (fun x => flattenNeed x.1 ++ flattenNeed x.2)
  | Need.none => by unfold forkNeedGo; exact ku_pure fun y => by simp [flattenNeed]
  | Need.this _ => by
    unfold forkNeedGo
    exact ku_bind (ku_re []) fun r0 => ku_bind (ku_re _) fun r1 => ku_pure fun y => by
      simp [flattenNeed]
  | Need.pair p q => by
    unfold forkNeedGo
    refine ku_bind (kus_forkNeedGo p) fun x => ?_
    rcases x with ⟨h0, h1⟩
    refine ku_bind (ku_mono (kus_frame (flattenNeed h0 ++ flattenNeed h1) (kus_forkNeedGo q)) (fun y => by simp)
      (fun _ _ => Nat.le_refl _)) fun x => ?_
    rcases x with ⟨t0, t1⟩
    exact ku_pure fun y => by simp only [flattenNeed, List.count_append]; omega
  | Need.both _ h t => by
    unfold forkNeedGo
    refine ku_bind (ku_re []) fun r0 => ku_bind (ku_re _) fun r1 => ?_
    refine ku_bind (kus_frame ([] ++ [r0] ++ [r1]) (kus_forkNeedGo h)) fun x => ?_
    rcases x with ⟨h0, h1⟩
    refine ku_bind (ku_mono (kus_frame (flattenNeed h0 ++ flattenNeed h1 ++ ([] ++ [r0] ++ [r1]))
      (kus_forkNeedGo t)) (fun y => by simp) (fun _ _ => Nat.le_refl _)) fun x => ?_
    rcases x with ⟨t0, t1⟩
    exact ku_pure fun y => by simp only [flattenNeed, List.count_append, List.count_cons]; omega

/-- **`+fork-sure`**: both halves from fresh registers (the field `forkSure` of `KUStepsS` is it
from the sure need's registers). -/
theorem kus_forkSure (sur : Sure S) (o o0 o1 : Nat) :
    KUC (Map := Map) [] (forkSure sur o o0 o1)
      (fun x => flattenNeed x.1.ned ++ flattenNeed x.2.ned) := by
  unfold forkSure forkNeed
  refine ku_bind (r1 := fun x : Need × Need => flattenNeed x.1 ++ flattenNeed x.2)
    (ku_bind (kus_forkNeedGo sur.ned) fun x => ?_) fun x => ?_
  · rcases x with ⟨n0, n1⟩
    refine ku_bind (ku_ofRB (rb_emit _) _) fun barg => ku_bind (ku_ofRB (rb_emir _ _) _) fun _ =>
      ku_bind (ku_ofRB (rb_emir _ _) _) fun _ => ku_pure (ro := fun x : Need × Need => flattenNeed x.1 ++ flattenNeed x.2)
        fun y => Nat.le_refl _
  · rcases x with ⟨n0, n1⟩
    exact ku_pure fun y => Nat.le_refl _

/-- **`+fork-sure` at every measure** (the field `forkSure` of `KUStepsS`, track O39): the loop takes
fresh registers and keeps the blocks; the join block `barg` defines the sure need's registers (its
parameters, counted out of `ri`); the two hop blocks `+emir` puts at `o0` and `o1` define nothing. -/
theorem DAx.forkSure {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (sur : Sure S) (o o0 o1 : Nat) :
    kurT (Map := Map) id (fun _ => True) (fun _ => True) (flattenNeed sur.ned) (Comp.forkSure sur o o0 o1)
      (fun _ _ => True) (fun x => flattenNeed x.1.ned ++ flattenNeed x.2.ned) D := by
  have G : kurT (Map := Map) id (fun _ => True) (fun _ => True) [] (forkNeedGo sur.ned) (fun _ _ => True)
      (fun x => flattenNeed x.1 ++ flattenNeed x.2) D :=
    Dx.same (kur_ku (kus_forkNeedGo sur.ned) fun _ _ _ _ _ _ => trivial) (fun g x g' e => by
      rcases x with ⟨n0, n1⟩
      obtain ⟨⟨k, rfl⟩, -⟩ := forkNeedGo_spec sur.ned g g' n0 n1 e
      rfl) (fw_forkNeedGo (E := fun _ => True) kc_needSteps sur.ned)
  unfold Comp.forkSure forkNeed
  refine kur_bind (J₁ := fun _ _ => True) (R := fun _ _ => True) (r1 := fun x : Need × Need => flattenNeed x.1 ++ flattenNeed x.2)
    (kur_bind (J₁ := fun _ _ => True) (R := fun _ _ => True) (Q := fun _ _ => True)
      (kur_conseq (kur_frame G (flattenNeed sur.ned) (F := fun _ => True) fun _ _ _ _ => trivial)
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun y => by simp)
      (fun _ y => Nat.le_refl _)) fun x => ?_) fun x => ?_
  · rcases x with ⟨n0, n1⟩
    refine kur_bind (Dx.emit _ _ (flattenNeed n0 ++ flattenNeed n1) fun y => by
      simp only [blockDefs, List.filterMap_nil, List.append_nil, List.count_append]; omega) fun barg => ?_
    refine kur_bind (Dx.emir _ _ _ (flattenNeed n0 ++ flattenNeed n1) fun y => by simp [blockDefs]) fun _ => ?_
    refine kur_bind (Dx.emir _ _ _ (flattenNeed n0 ++ flattenNeed n1) fun y => by simp [blockDefs]) fun _ => ?_
    exact kur_pure (fun _ _ => trivial) fun y => Nat.le_refl _
  · rcases x with ⟨n0, n1⟩
    exact kur_pure (fun _ _ => trivial) fun y => Nat.le_refl _

/-! ## `+sect` -/

/-- **`+sect`** (the field `sect` of `KUStepsS`): the two branch results' trees under one fork at the
two fresh blocks where the branches begin (track K1: the keys of `cw` remembered by `D`). -/
theorem kur_sect {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (nex0 nex1 : NextL S) (o0 o1 : Nat)
    (rb : List Nat) (cb cw : Map (Nat × List Nat)) (hk : KeysIn D cw) :
    kurT (Map := Map) id (fun _ => True) (fun g => LL nex0.laz g ∧ LL nex1.laz g) (sarR nex0.laz ++ sarR nex1.laz)
      (sect nex0 nex1 o0 o1 rb cb cw) (fun x g => LL x.1 g) (fun x => sarR x.1) D := by
  unfold sect
  split
  · exact kur_fail
  · have F01 : BoMono (Map := Map) id fun g => LL nex0.laz g ∧ LL nex1.laz g :=
      fun g g' k h => ⟨boMono_ll _ g g' k h.1, boMono_ll _ g g' k h.2⟩
    refine kur_bind (kur_emitF Dx kuLift_id F01 _ _ rfl keepI_true) fun o0b => ?_
    refine kur_bind (kur_emitF Dx kuLift_id (F := fun g => o0b < g.bo ∧ (LL nex0.laz g ∧ LL nex1.laz g))
      (fun g g' k h => ⟨Nat.lt_of_lt_of_le h.1 k, F01 g g' k h.2⟩) _ _ rfl keepI_true) fun o1b => ?_
    have F3 : BoMono (Map := Map) id fun g => o1b < g.bo ∧ (o0b < g.bo ∧ (LL nex0.laz g ∧ LL nex1.laz g)) :=
      fun g g' k h => ⟨Nat.lt_of_lt_of_le h.1 k, Nat.lt_of_lt_of_le h.2.1 k, F01 g g' k h.2.2⟩
    refine kur_bind (kurs_rbF F3 (rbs_liftS kuLift_id (kuStepsI_true (S := S)) (NC.setTag' _ _) (Dx.setTag _ _)) _) fun _ => ?_
    refine kur_bind (kurs_rbF F3 (rbs_liftS kuLift_id (kuStepsI_true (S := S)) (NC.setTag' _ _) (Dx.setTag _ _)) _) fun _ => ?_
    refine kur_bind (kurs_rbF F3 (rbs_liftS kuLift_id (kuStepsI_true (S := S) (C := fun _ _ => True)) trivial
      (Dx.rb rb_get (fun g x g' e => by cases e; rfl) KC.get')) _) fun g => ?_
    dsimp only
    refine kur_ite _ ?_ (kur_bind (kurs_rbF F3 (Dx.sectThread _ _ _ _ _ hk) _) fun _ => ?_)
    all_goals
      refine kur_ite _ kur_fail (kur_ite _ kur_fail ?_)
      refine kur_pure (fun g h => ll_fork1 h.2.1 h.1 h.2.2.1 h.2.2.2) fun y => ?_
      show (sarR (mk Sure.bunt [((o0b, nex0.laz), (o1b, nex1.laz))] [])).count y ≤ _
      rw [sarR_fork1]; exact Nat.le_refl _

/-! ## `+past` of a fork -/

/-- The fork entries of `+past-fork`'s tree: each kid under one bond at its own label. -/
def pastWrap (e : ForkE S) : ForkE S :=
  ((e.1.1, mk Sure.bunt [] [(e.1.1, e.1.2)]), (e.2.1, mk Sure.bunt [] [(e.2.1, e.2.2)]))

theorem regsL_pastWrap : ∀ f : List (ForkE S), regsL (forkEntries (f.map pastWrap)) = regsL (forkEntries f)
  | [] => rfl
  | ((oy, y), (on, n)) :: rest => by
    simp only [List.map_cons, pastWrap]
    rw [regsL_fork_cons, regsL_fork_cons, regsL_pastWrap rest, sarR_bond1, sarR_bond1]

theorem mem_pastWrap : ∀ (f : List (ForkE S)) (e : Nat × Lazy S), e ∈ forkEntries (f.map pastWrap) →
    e ∈ forkEntries f ∨ ∃ l, e = (e.1, mk Sure.bunt [] [(e.1, l)]) ∧ (e.1, l) ∈ forkEntries f
  | [], e, h => by simp [forkEntries] at h
  | ((oy, y), (on, n)) :: rest, e, h => by
    have hm : ∀ x, x ∈ forkEntries (((oy, y), (on, n)) :: rest) ↔
        x = (oy, y) ∨ (x ∈ entries y ∨ x = (on, n) ∨ x ∈ entries n) ∨ x ∈ forkEntries rest := fun x => by
      simp only [forkEntries, List.cons_append, List.mem_cons, List.mem_append]
    simp only [List.map_cons, pastWrap, forkEntries, entries, bondEntries, List.append_nil, List.cons_append,
      List.mem_cons, List.mem_append] at h
    rcases h with rfl | rfl | (h | rfl | rfl | h) | h
    · exact Or.inr ⟨y, rfl, (hm _).2 (Or.inl rfl)⟩
    · exact Or.inl ((hm _).2 (Or.inl rfl))
    · exact Or.inl ((hm _).2 (Or.inr (Or.inl (Or.inl h))))
    · exact Or.inr ⟨n, rfl, (hm _).2 (Or.inr (Or.inl (Or.inr (Or.inl rfl))))⟩
    · exact Or.inl ((hm _).2 (Or.inr (Or.inl (Or.inr (Or.inl rfl)))))
    · exact Or.inl ((hm _).2 (Or.inr (Or.inl (Or.inr (Or.inr h)))))
    · rcases mem_pastWrap rest e h with h | ⟨l, he, hl⟩
      · exact Or.inl ((hm _).2 (Or.inr (Or.inr h)))
      · exact Or.inr ⟨l, he, (hm _).2 (Or.inr (Or.inr hl))⟩

/-- **`+past` of a fork** (the field `pastFork` of `KUStepsS`): no register is added, `LL` is kept. -/
theorem pastFork_count_ll (cod : Bell → Option Bool) (laz l : Lazy S) (nom : Nomm)
    (h : pastFork cod laz nom = some l) :
    (∀ y, (sarR l).count y ≤ (sarR laz).count y) ∧ ∀ g : Comp.Gen Map, LL laz g → LL l g := by
  unfold pastFork at h
  split at h
  · cases h
  · cases h; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  · cases h
    rcases laz with ⟨s, f, b⟩
    have hf : (f.map fun e => ((e.1.1, mk Sure.bunt [] [(e.1.1, e.1.2)]), (e.2.1, mk Sure.bunt [] [(e.2.1, e.2.2)])))
        = f.map pastWrap := rfl
    simp only [sure_mk, fork_mk, bond_mk, hf]
    have hent : ∀ e ∈ entries (mk s (f.map pastWrap) b), e ∈ entries (mk s f b) ∨
        ∃ l, e = (e.1, mk Sure.bunt [] [(e.1, l)]) ∧ (e.1, l) ∈ entries (mk s f b) := by
      intro e he
      simp only [entries, List.mem_append] at he ⊢
      rcases he with he | he
      · exact Or.inl (Or.inl he)
      · rcases mem_pastWrap f e he with he | ⟨l, h1, h2⟩
        · exact Or.inl (Or.inr he)
        · exact Or.inr ⟨l, h1, Or.inr h2⟩
    refine ⟨fun y => ?_, fun g hl => ⟨fun e he => ?_, fun e he => ?_⟩⟩
    · rw [sarR_mk, sarR_mk, regsL_pastWrap]; exact Nat.le_refl _
    · rcases List.mem_cons.mp he with rfl | he
      · have := hl.1 _ (List.mem_cons_self ..)
        simp only [fork_mk, bond_mk, List.map_map] at this ⊢
        exact this
      · rcases hent e he with he | ⟨l, h1, h2⟩
        · exact hl.1 e (List.mem_cons_of_mem _ he)
        · rw [h1]; simp
    · rcases hent e he with he | ⟨l, h1, h2⟩
      · exact hl.2 e he
      · exact hl.2 (e.1, l) h2

/-! ## `+fork` -/

theorem oo_spec {g g' : Comp.Gen Map} {a : Nat} (e : (oo : CM Map Nat) g = some (a, g')) :
    a = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.re = g.re := by
  cases e; exact ⟨rfl, rfl, rfl⟩

theorem rb_copyTag (frm : Nat) (tos : List Nat) : RB (Map := Map) (copyTag frm tos) := fun g x g' e => by
  unfold copyTag at e
  split at e
  · cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem rb_insertHop (a o1 o2 : Nat) : RB (Map := Map) (insertHop a o1 o2) := fun g x g' e => by
  unfold insertHop at e
  split at e
  · cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.mp e
    split at e
    · split at e
      · cases e
      · cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · cases e

/-- At one node: bonds at distinct labels, forks at distinct `yes` labels. -/
def NCn (l : Lazy S) : Prop := (l.bond.map (·.1)).Nodup ∧ (l.fork.map (·.1.1)).Nodup

/-- Entries whose nodes have `NCn` and whose labels lie in `[lo, hi)`. -/
def FE (lo hi : Nat) (L : List (Nat × Lazy S)) : Prop := ∀ e ∈ L, NCn e.2 ∧ lo ≤ e.1 ∧ e.1 < hi

theorem FE.mono {lo hi lo' hi' : Nat} {L : List (Nat × Lazy S)} (h : FE lo hi L) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    FE lo' hi' L := fun e he => by
  obtain ⟨a, b, c⟩ := h e he; exact ⟨a, by omega, by omega⟩

theorem fork_yes_mem : ∀ {f : List (ForkE S)} {fe : ForkE S}, fe ∈ f → fe.1 ∈ forkEntries f
  | [], _, h => absurd h List.not_mem_nil
  | ((oy, y), (on, n)) :: rest, fe, h => by
    simp only [forkEntries, List.cons_append, List.mem_cons, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (fork_yes_mem h))

theorem ll_of_FE {l : Lazy S} {lo : Nat} {g : Comp.Gen Map} (hn : NCn l) (hf : FE lo g.bo (entries l)) : LL l g :=
  ⟨fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact hn
    · exact (hf e he).1, fun e he => (hf e he).2.2⟩

/-- **A step's effect on the measure**: `re` and `bo` grow, and `D` grows by the fresh registers at
most (track O39, the steps of `+fork` that define nothing). -/
def DLe (D : Comp.Gen Map → Nat → Nat) (g g' : Comp.Gen Map) : Prop :=
  g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧ ∀ y, D g' y ≤ D g y + fr g.re g'.re y

theorem DLe.trans {D : Comp.Gen Map → Nat → Nat} {g g1 g2 : Comp.Gen Map} (h1 : DLe D g g1) (h2 : DLe D g1 g2) :
    DLe D g g2 :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, fun y => by
    have := h1.2.2 y; have := h2.2.2 y; have := fr_add h1.1 h2.1 y; omega⟩

theorem kur_dle {α : Type} {D : Comp.Gen Map → Nat → Nat} {m : CM Map α} {g g' : Comp.Gen Map} {x : α} {ri : List Nat}
    (h : kurT id (fun _ => True) (fun _ => True) ri m (fun _ _ => True) (fun _ => ri) D) (e : m g = some (x, g')) :
    DLe D g g' := by
  obtain ⟨l, b, c, -, -⟩ := h g x g' trivial e
  exact ⟨l, b, fun y => by
    have c' : D g' y + ri.count y ≤ D g y + ri.count y + fr g.re g'.re y := c y
    omega⟩

theorem copyTag_blocks (frm : Nat) (tos : List Nat) :
    ∀ (g : Comp.Gen Map) x g', copyTag frm tos g = some (x, g') → g'.blocks = g.blocks := by
  intro g x g' e
  unfold copyTag at e
  split at e
  · cases e; rfl
  · obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; rfl

/-- `+copy-tag` keeps `cond` (track K1). -/
theorem kc_copyTag (frm : Nat) (tos : List Nat) : KC (copyTag frm tos : CM Map Unit) := by
  constructor
  intro g x g' e
  unfold copyTag at e
  split at e
  · cases e; rfl
  · obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; rfl

section fork
variable (rc : Nat) {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
include Dx

set_option maxRecDepth 4096 in
mutual
/-- **The loop of `+fork`**: every register of both halves is fresh, every label of their trees is
new, each node keeps distinct labels. -/
theorem fk_loop : ∀ (l : Lazy S) (o o0 o1 b : Nat) (g g' : Comp.Gen Map) (x : Lazy S × Lazy S), b ≤ g.bo →
    (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) g = some (x, g') →
    g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧
    (∀ y, D g' y + (sarR x.1 ++ sarR x.2).count y ≤ D g y + (sarR l).count y + fr g.re g'.re y) ∧
    NCn x.1 ∧ NCn x.2 ∧ FE b g'.bo (entries x.1) ∧ FE b g'.bo (entries x.2)
  | mk sur fk bd, o, o0, o1, b, g, g', x, hb, e => by
    rw [forkLoop] at e
    obtain ⟨⟨s0, s1⟩, g1, e1, e⟩ := bind_some e
    obtain ⟨l1, k1, c1, -, -⟩ := Dx.forkSure sur o o0 o1 g _ g1 trivial e1
    dsimp only [id] at l1 k1 c1
    obtain ⟨⟨f0, f1⟩, g2, e2, e⟩ := bind_some e
    obtain ⟨l2, k2, c2, nf0, nf1, F0, F1⟩ := fk_forks fk b g1 g2 _ (Nat.le_trans hb k1) e2
    obtain ⟨⟨b0, b1⟩, g3, e3, e⟩ := bind_some e
    obtain ⟨l3, k3, c3, nb0, nb1, B0, B1⟩ := fk_bonds bd b g2 g3 _ (by omega) e3
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨by omega, by omega, fun y => ?_, ⟨nb0, nf0⟩, ⟨nb1, nf1⟩, fun e he => ?_, fun e he => ?_⟩
    · have := c1 y; have := c2 y; have := c3 y; have := fr_add l1 l2 y; have := fr_add (Nat.le_trans l1 l2) l3 y
      simp only [sarR_mk, List.count_append, List.count_nil] at *
      omega
    · simp only [entries, List.mem_append] at he
      rcases he with he | he
      · exact B0 e he
      · exact (F0.mono (Nat.le_refl _) k3) e he
    · simp only [entries, List.mem_append] at he
      rcases he with he | he
      · exact B1 e he
      · exact (F1.mono (Nat.le_refl _) k3) e he

theorem fk_forks : ∀ (fk : List (ForkE S)) (b : Nat) (g g' : Comp.Gen Map) (x : List (ForkE S) × List (ForkE S)),
    b ≤ g.bo → (forkForks rc fk : CM Map (List (ForkE S) × List (ForkE S))) g = some (x, g') →
    g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧
    (∀ y, D g' y + (regsL (forkEntries x.1) ++ regsL (forkEntries x.2)).count y ≤
      D g y + (regsL (forkEntries fk)).count y + fr g.re g'.re y) ∧
    (x.1.map (·.1.1)).Nodup ∧ (x.2.map (·.1.1)).Nodup ∧ FE b g'.bo (forkEntries x.1) ∧ FE b g'.bo (forkEntries x.2)
  | [], b, g, g', x, hb, e => by
    rw [forkForks] at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun y => by simp [forkEntries, regsL], List.nodup_nil, List.nodup_nil,
      fun e he => by simp [forkEntries] at he, fun e he => by simp [forkEntries] at he⟩
  | ((oy, y), (on, n)) :: rest, b, g, g', x, hb, e => by
    rw [forkForks] at e
    obtain ⟨a1, g1, e1, e⟩ := bind_some e
    obtain ⟨rfl, o1, r1⟩ := oo_spec e1
    obtain ⟨a2, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, o2, r2⟩ := oo_spec e2
    obtain ⟨a3, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, o3, r3⟩ := oo_spec e3
    obtain ⟨a4, g4, e4, e⟩ := bind_some e
    obtain ⟨rfl, o4, r4⟩ := oo_spec e4
    obtain ⟨a5, g5, e5, e⟩ := bind_some e
    obtain ⟨rfl, o5, r5⟩ := oo_spec e5
    obtain ⟨a6, g6, e6, e⟩ := bind_some e
    obtain ⟨rfl, o6, r6⟩ := oo_spec e6
    obtain ⟨u7, g7, e7, e⟩ := bind_some e
    obtain ⟨l7, k7⟩ := rb_copyTag _ _ _ _ _ e7
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    obtain ⟨l8, k8⟩ := rb_copyTag _ _ _ _ _ e8
    obtain ⟨⟨ly0, ly1⟩, g9, e9, e⟩ := bind_some e
    obtain ⟨l9, k9, c9, ny0, ny1, Y0, Y1⟩ := fk_loop y _ _ _ b g8 g9 _ (by omega) e9
    obtain ⟨⟨ln0, ln1⟩, g10, e10, e⟩ := bind_some e
    obtain ⟨l10, k10, c10, nn0, nn1, N0, N1⟩ := fk_loop n _ _ _ b g9 g10 _ (by omega) e10
    obtain ⟨py, g11, e11, e⟩ := bind_some e
    obtain ⟨l11, k11⟩ := rb_proxy _ _ _ _ _ e11
    obtain ⟨pn, g12, e12, e⟩ := bind_some e
    obtain ⟨l12, k12⟩ := rb_proxy _ _ _ _ _ e12
    obtain ⟨oi1y, g13, e13, e⟩ := bind_some e
    obtain ⟨l13, k13⟩ := rb_emit _ _ _ _ e13
    obtain ⟨oi1n, g14, e14, e⟩ := bind_some e
    obtain ⟨l14, k14⟩ := rb_emit _ _ _ _ e14
    obtain ⟨u15, g15, e15, e⟩ := bind_some e
    obtain ⟨l15, k15⟩ := rb_insertHop _ _ _ _ _ _ e15
    obtain ⟨u16, g16, e16, e⟩ := bind_some e
    obtain ⟨l16, k16⟩ := rb_insertHop _ _ _ _ _ _ e16
    obtain ⟨⟨r0, r1⟩, g17, e17, e⟩ := bind_some e
    obtain ⟨l17, k17, c17, nr0, nr1, R0, R1⟩ := fk_forks rest (g.bo + 2) g16 g17 _ (by omega) e17
    have d8 : DLe D g g8 := (((((((kur_dle (Dx.oo []) e1).trans (kur_dle (Dx.oo []) e2)).trans
      (kur_dle (Dx.oo []) e3)).trans (kur_dle (Dx.oo []) e4)).trans (kur_dle (Dx.oo []) e5)).trans
      (kur_dle (Dx.oo []) e6)).trans (kur_dle (Dx.same (kur_rbN (rb_copyTag _ _)) (copyTag_blocks _ _) (kc_copyTag _ _)) e7)).trans
      (kur_dle (Dx.same (kur_rbN (rb_copyTag _ _)) (copyTag_blocks _ _) (kc_copyTag _ _)) e8)
    have d16 : DLe D g10 g16 := (((((kur_dle (Dx.proxy _ _ []) e11).trans
      (kur_dle (Dx.proxy _ _ []) e12)).trans
      (kur_dle (Dx.emit0 _ (by simp [blockDefs]) []) e13)).trans (kur_dle (Dx.emit0 _ (by simp [blockDefs]) []) e14)).trans
      (kur_dle (Dx.insertHop _ _ _ []) e15)).trans (kur_dle (Dx.insertHop _ _ _ []) e16)
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hy : ∀ (r : List (ForkE S)), FE (g.bo + 2) g17.bo (forkEntries r) → ∀ a, a < g.bo + 2 →
        a ∉ r.map (·.1.1) := fun r R a ha hm => by
      obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hm
      have := (R _ (fork_yes_mem hfe)).2.1; omega
    have hmem : ∀ (oy' on' : Nat) (y' n' : Lazy S) (r : List (ForkE S)) (e : Nat × Lazy S),
        e ∈ forkEntries (((oy', y'), (on', n')) :: r) →
        e = (oy', y') ∨ e ∈ entries y' ∨ e = (on', n') ∨ e ∈ entries n' ∨ e ∈ forkEntries r := fun _ _ _ _ _ _ h => by
      simp only [forkEntries, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with h | (h | h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    refine ⟨by omega, by omega, fun z => ?_, ?_, ?_, fun e he => ?_, fun e he => ?_⟩
    · have := c9 z; have := c10 z; have := c17 z; have := d8.2.2 z; have := d16.2.2 z
      have := fr_add l9 l10 z
      have : g9.re ≤ g10.re := l10
      have := fr_add (Nat.le_trans l9 l10) (show g10.re ≤ g16.re by omega) z
      have := fr_add (show g8.re ≤ g16.re by omega) l17 z
      have := fr_add (show g.re ≤ g8.re by omega) (show g8.re ≤ g17.re by omega) z
      simp only [regsL_fork_cons, List.count_append] at *
      omega
    · exact List.nodup_cons.mpr ⟨hy r0 R0 g.bo (by omega), nr0⟩
    · exact List.nodup_cons.mpr ⟨hy r1 R1 g1.bo (by omega), nr1⟩
    · rcases hmem _ _ _ _ _ e he with rfl | he | rfl | he | he
      · exact ⟨ny0, by omega, by omega⟩
      · exact (Y0.mono (Nat.le_refl _) (by omega)) e he
      · exact ⟨nn0, by omega, by omega⟩
      · exact (N0.mono (Nat.le_refl _) (by omega)) e he
      · exact (R0.mono (by omega) (Nat.le_refl _)) e he
    · rcases hmem _ _ _ _ _ e he with rfl | he | rfl | he | he
      · exact ⟨ny1, by omega, by omega⟩
      · exact (Y1.mono (Nat.le_refl _) (by omega)) e he
      · exact ⟨nn1, by omega, by omega⟩
      · exact (N1.mono (Nat.le_refl _) (by omega)) e he
      · exact (R1.mono (by omega) (Nat.le_refl _)) e he

theorem fk_bonds : ∀ (bd : List (Nat × Lazy S)) (b : Nat) (g g' : Comp.Gen Map)
    (x : List (Nat × Lazy S) × List (Nat × Lazy S)), b ≤ g.bo →
    (forkBonds rc bd : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) g = some (x, g') →
    g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧
    (∀ y, D g' y + (regsL (bondEntries x.1) ++ regsL (bondEntries x.2)).count y ≤
      D g y + (regsL (bondEntries bd)).count y + fr g.re g'.re y) ∧
    (x.1.map (·.1)).Nodup ∧ (x.2.map (·.1)).Nodup ∧ FE b g'.bo (bondEntries x.1) ∧ FE b g'.bo (bondEntries x.2)
  | [], b, g, g', x, hb, e => by
    rw [forkBonds] at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun y => by simp [bondEntries, regsL], List.nodup_nil, List.nodup_nil,
      fun e he => by simp [bondEntries] at he, fun e he => by simp [bondEntries] at he⟩
  | (ob, lb) :: rest, b, g, g', x, hb, e => by
    rw [forkBonds] at e
    obtain ⟨a1, g1, e1, e⟩ := bind_some e
    obtain ⟨rfl, o1, r1⟩ := oo_spec e1
    obtain ⟨a2, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, o2, r2⟩ := oo_spec e2
    obtain ⟨a3, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, o3, r3⟩ := oo_spec e3
    obtain ⟨u4, g4, e4, e⟩ := bind_some e
    obtain ⟨l4, k4⟩ := rb_copyTag _ _ _ _ _ e4
    obtain ⟨⟨l0', l1'⟩, g5, e5, e⟩ := bind_some e
    obtain ⟨l5, k5, c5, n0, n1, L0, L1⟩ := fk_loop lb _ _ _ b g4 g5 _ (by omega) e5
    obtain ⟨p, g6, e6, e⟩ := bind_some e
    obtain ⟨l6, k6⟩ := rb_proxy _ _ _ _ _ e6
    obtain ⟨oi1, g7, e7, e⟩ := bind_some e
    obtain ⟨l7, k7⟩ := rb_emit _ _ _ _ e7
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    obtain ⟨l8, k8⟩ := rb_insertHop _ _ _ _ _ _ e8
    obtain ⟨⟨r0, r1⟩, g9, e9, e⟩ := bind_some e
    obtain ⟨l9, k9, c9, nr0, nr1, R0, R1⟩ := fk_bonds rest (g.bo + 2) g8 g9 _ (by omega) e9
    have d4 : DLe D g g4 := (((kur_dle (Dx.oo []) e1).trans (kur_dle (Dx.oo []) e2)).trans
      (kur_dle (Dx.oo []) e3)).trans (kur_dle (Dx.same (kur_rbN (rb_copyTag _ _)) (copyTag_blocks _ _) (kc_copyTag _ _)) e4)
    have d8 : DLe D g5 g8 := ((kur_dle (Dx.proxy _ _ []) e6).trans
      (kur_dle (Dx.emit0 _ (by simp [blockDefs]) []) e7)).trans (kur_dle (Dx.insertHop _ _ _ []) e8)
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hy : ∀ (r : List (Nat × Lazy S)), FE (g.bo + 2) g9.bo (bondEntries r) → ∀ a, a < g.bo + 2 →
        a ∉ r.map (·.1) := fun r R a ha hm => by
      obtain ⟨be, hbe, rfl⟩ := List.mem_map.mp hm
      have := (R _ (bond_mem_entries hbe)).2.1; omega
    have hmem : ∀ (o' : Nat) (l' : Lazy S) (r : List (Nat × Lazy S)) (e : Nat × Lazy S),
        e ∈ bondEntries ((o', l') :: r) → e = (o', l') ∨ e ∈ entries l' ∨ e ∈ bondEntries r := fun _ _ _ _ h => by
      simp only [bondEntries, List.cons_append, List.mem_cons, List.mem_append] at h
      exact h
    refine ⟨by omega, by omega, fun z => ?_, ?_, ?_, fun e he => ?_, fun e he => ?_⟩
    · have := c5 z; have := c9 z; have := d4.2.2 z; have := d8.2.2 z
      have := fr_add (show g.re ≤ g4.re by omega) l5 z
      have := fr_add (show g.re ≤ g5.re by omega) (show g5.re ≤ g8.re by omega) z
      have := fr_add (show g5.re ≤ g8.re by omega) l9 z
      have := fr_add (show g.re ≤ g5.re by omega) (show g5.re ≤ g9.re by omega) z
      simp only [regsL_bond_cons, List.count_append] at *
      omega
    · exact List.nodup_cons.mpr ⟨hy r0 R0 g.bo (by omega), nr0⟩
    · exact List.nodup_cons.mpr ⟨hy r1 R1 g1.bo (by omega), nr1⟩
    · rcases hmem _ _ _ e he with rfl | he | he
      · exact ⟨n0, by omega, by omega⟩
      · exact (L0.mono (Nat.le_refl _) (by omega)) e he
      · exact (R0.mono (by omega) (Nat.le_refl _)) e he
    · rcases hmem _ _ _ e he with rfl | he | he
      · exact ⟨n1, by omega, by omega⟩
      · exact (L1.mono (Nat.le_refl _) (by omega)) e he
      · exact (R1.mono (by omega) (Nat.le_refl _)) e he
end

/-- **`+fork`** (the field `fork` of `KUStepsS`): both halves' trees from fresh registers and new
labels, each with `LL`. -/
theorem kur_forkL (nex : NextL S) :
    kurT (Map := Map) id (fun _ => True) (fun g => LL nex.laz g) (sarR nex.laz) (forkL nex rc)
      (fun x g => LL x.1.laz g ∧ LL x.2.laz g) (fun x => sarR x.1.laz ++ sarR x.2.laz) D := by
  intro g x g' p e
  unfold forkL at e
  obtain ⟨a1, g1, e1, e⟩ := bind_some e
  obtain ⟨rfl, o1, r1⟩ := oo_spec e1
  obtain ⟨a2, g2, e2, e⟩ := bind_some e
  obtain ⟨rfl, o2, r2⟩ := oo_spec e2
  split at e
  · cases e
  obtain ⟨⟨l0, l1⟩, g3, e3, e⟩ := bind_some e
  obtain ⟨l3, k3, c3, n0, n1, F0, F1⟩ := fk_loop rc Dx nex.laz _ _ _ 0 g2 g3 _ (Nat.zero_le _) e3
  have d2 : DLe D g g2 := (kur_dle (Dx.oo []) e1).trans (kur_dle (Dx.oo []) e2)
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨show g.re ≤ g3.re by omega, show g.bo ≤ g3.bo by omega, fun y => ?_, ⟨ll_of_FE n0 F0, ll_of_FE n1 F1⟩,
    fun _ _ => trivial⟩
  have h3 : D g3 y + (sarR l0 ++ sarR l1).count y ≤ D g2 y + (sarR nex.laz).count y + fr g2.re g3.re y := c3 y
  have h2 := d2.2.2 y
  have : fr g2.re g3.re y = fr g.re g3.re y := by rw [r2, r1]
  have : fr g.re g2.re y = 0 := by rw [r2, r1]; unfold fr; split <;> omega
  show D g3 y + (sarR l0 ++ sarR l1).count y ≤ D g y + (sarR nex.laz).count y + fr g.re g3.re y
  omega

end fork

/-! ## `+leap` (the field `leap` of `KUStepsS`)

The facts are `Compiler.leap_keeps` (`CompRunSixLInv.lean`, over any `S` since track O28) in the
vocabulary `lregs` / `LKeys`; here they are read in the vocabulary `sarR` / `LabUniq` by two bridges
(`lregs_count`: the same count of every register; `lkeys_iff`). -/

mutual
/-- **`lregs` and `sarR` count every register alike** (they list the registers of the same tree in
another order). -/
theorem lregs_count : ∀ (l : Lazy S) (y : Nat), (Compiler.lregs l).count y = (sarR l).count y
  | mk s f b, y => by
    have F := fregs_count f y
    have B := bregs_count b y
    simp only [Compiler.lregs, sarR_mk, List.count_append] at *
    omega

theorem fregs_count : ∀ (f : List (ForkE S)) (y : Nat), (Compiler.fregs f).count y = (regsL (forkEntries f)).count y
  | [], y => by simp [Compiler.fregs, forkEntries, regsL]
  | ((oy, yl), (on, n)) :: rest, y => by
    have Y := lregs_count yl y
    have N := lregs_count n y
    have R := fregs_count rest y
    simp only [Compiler.fregs, regsL_fork_cons, List.count_append] at *
    omega

theorem bregs_count : ∀ (b : List (Nat × Lazy S)) (y : Nat), (Compiler.bregs b).count y = (regsL (bondEntries b)).count y
  | [], y => by simp [Compiler.bregs, bondEntries, regsL]
  | (o, l) :: rest, y => by
    have L := lregs_count l y
    have R := bregs_count rest y
    simp only [Compiler.bregs, regsL_bond_cons, List.count_append] at *
    omega
end

theorem flatMap_lregs_count (y : Nat) : ∀ bys : List (Lazy S),
    (bys.flatMap Compiler.lregs).count y = (bys.flatMap sarR).count y
  | [] => rfl
  | b :: bys => by
    simp only [List.flatMap_cons, List.count_append, lregs_count b y, flatMap_lregs_count y bys]

mutual
/-- **`LKeys` is `LabUniq`** (distinct yes labels of the forks and labels of the bonds at every node). -/
theorem lkeys_iff : ∀ l : Lazy S, Compiler.LKeys l ↔ LabUniq l
  | mk s f b => by
    have F := fkeys_iff f
    have B := bkeys_iff b
    rw [labUniq_mk]
    simp only [Compiler.LKeys]
    exact ⟨fun ⟨k1, k2, k3, k4⟩ => ⟨k2, k1, B.mp k4, F.mp k3⟩, fun ⟨k2, k1, k4, k3⟩ => ⟨k1, k2, F.mpr k3, B.mpr k4⟩⟩

theorem fkeys_iff : ∀ f : List (ForkE S), Compiler.FKeys f ↔ ∀ x ∈ f, LabUniq x.1.2 ∧ LabUniq x.2.2
  | [] => by simp [Compiler.FKeys]
  | ((oy, y), (on, n)) :: rest => by
    have Y := lkeys_iff y
    have N := lkeys_iff n
    have R := fkeys_iff rest
    simp only [Compiler.FKeys, List.forall_mem_cons]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨Y.mp a, N.mp b⟩, R.mp c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨Y.mpr a, N.mpr b, R.mpr c⟩⟩

theorem bkeys_iff : ∀ b : List (Nat × Lazy S), Compiler.BKeys b ↔ ∀ e ∈ b, LabUniq e.2
  | [] => by simp [Compiler.BKeys]
  | (o, l) :: rest => by
    have L := lkeys_iff l
    have R := bkeys_iff rest
    simp only [Compiler.BKeys, List.forall_mem_cons]
    exact ⟨fun ⟨a, c⟩ => ⟨L.mp a, R.mp c⟩, fun ⟨a, c⟩ => ⟨L.mpr a, R.mpr c⟩⟩
end

/-- **`+leap`** (the field `leap` of `KUStepsS`): the rest and the `by`s take their registers from
the input's, and each keeps `LL`.  `Compiler.leap_keeps` read by `lregs_count` and `lkeys_iff`; the
labels below `bo` by `leap_lab`. -/
theorem leap_count_ll {laz rest : Lazy S} {q r : Nomm} {bys : List (Lazy S)}
    (h : leap laz q r = some (some (rest, bys))) :
    (∀ y, (sarR rest ++ bys.flatMap sarR).count y ≤ (sarR laz).count y) ∧
      ∀ g : Comp.Gen Map, LL laz g → LL rest g ∧ ∀ b ∈ bys, LL b g := by
  obtain ⟨rc, kk, -⟩ := Compiler.leap_keeps h
  refine ⟨fun y => ?_, fun g ⟨hu, hq⟩ => ?_⟩
  · have := rc y
    simp only [List.count_append, lregs_count, flatMap_lregs_count] at this ⊢
    exact this
  · obtain ⟨R, B⟩ := kk ((lkeys_iff laz).mpr hu)
    obtain ⟨Rq, Bq⟩ := leap_lab (Q := (· < g.bo)) h hq
    exact ⟨⟨(lkeys_iff rest).mp R, Rq⟩, fun b hb => ⟨(lkeys_iff b).mp (B b hb), Bq b hb⟩⟩

/-! ## `KUStepsS` -/

/-- **`KUStepsS`, every field proved, at every measure** (track O39: `D` with `DAx D`; `defD` at
`dAx_defD`): `kur_forkL`, `DAx.forkSure`, `kur_sect`, `pastFork_count_ll`,
`leap_count_ll` (`+crash-need`, a field until track O32, is `kurs_crashNeedS`). -/
theorem kuStepsS {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) : KUStepsS S Map D where
  fork := fun nex rc => kur_forkL rc Dx nex
  forkSure := Dx.forkSure
  sect := kur_sect Dx
  pastFork := pastFork_count_ll
  leap := fun _ _ _ _ _ h => leap_count_ll h

/-- **`GX` and `LG` through every run of `runLCS2`** (track O22; since track O28 with no
hypothesis): the registers of the result's whole lazy tree are distinct and below `re` when the
goal's are, by `gx_of_count` from `kurs_run` at `kuStepsIS_true`. -/
theorem gx_runLCS2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm)
    (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) (s s' : GenSf Map) (x : NextL S)
    (hx : GX s.g.re goal) (hl : LG goal s.g) (h : runLCS2 env snd sup nm goal region s = some (x, s'))
    (hg : GoalNoArgs goal := by trivial) :
    GX s'.g.re x.goal ∧ LG x.goal s'.g := by
  obtain ⟨le, -, c, lg, -⟩ := kurs_run (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps) (fun _ => kuStepsS dAx_noD) (gFam_const _)
    (KUStepsIS.toG kuStepsIS_true kuForkI_true) env snd (fun _ => false) nm sup [] () [] goal region
    (goalJ_noA_iff.mpr hg) s x s' hl h
  have G := gx_sarG hx
  exact ⟨gx_of_count G.1 G.2 le (cnt_ofNoD c), lg⟩

#check @rb_emir
#check @kus_forkNeedGo
#check @kus_forkSure
#check @DAx.forkSure
#check @rb_sectStep
#check @rb_foldlM_sectStep
#check @rb_jabBlock
#check @rb_sectThread
#check @kur_sect
#check @pastWrap
#check @regsL_pastWrap
#check @mem_pastWrap
#check @pastFork_count_ll
#check @oo_spec
#check @rb_copyTag
#check @rb_insertHop
#check @NCn
#check @FE
#check @lregs_count
#check @flatMap_lregs_count
#check @lkeys_iff
#check @leap_count_ll
#check @fork_yes_mem
#check @ll_of_FE
#check @fk_loop
#check @fk_forks
#check @fk_bonds
#check @kur_forkL
#check @kuStepsS
#check @gx_runLCS2
#print axioms kuStepsS
#print axioms gx_runLCS2
#print axioms kur_forkL
#print axioms leap_count_ll

end Raw
end SkaModel
end Formalization
