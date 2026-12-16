import lemmas.RunS.RunSplit

/-! # (INTO): the law of `+into` for a need with no soft entry (track RN1, 2026-12-16) (Fable)

`+into` (Hoon line 6410) takes the need of an edited noun apart into the need of the new part and the need of
the noun that is edited, at a new block.  `+into-need` (line 6366) walks the need along the axis: every step is
a step of `+split-need`, the walk goes into the half that `cap axe` names, the other half is a need of the
edited noun.  The ops `con` and those of `+lax-parts` are kept to the end of the walk and put in front of the
block then; the ops of `+lax-whole` (`+must-at`) go into the block at once, so they stand behind them.

This file is `RunSplit.lean` for `+into`: the relation `IntoL` with the `%lax` cases, its meaning on one store
(`IntoL.sem`), the entry of the block (`into_entry`), one `+into-sure` as an equation of runs (`into_step`), a
list of them (`inl_law`), and the law (`into_law`, `IntoPost`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Immediates, moves and conses on one store -/

/-- An op that only writes a register from registers: `imm`, `mov`, `con`. -/
def locP : Pole → Bool
  | Pole.imm _ _ => true
  | Pole.mov _ _ => true
  | Pole.con _ _ _ => true
  | _ => false

/-- What a list of immediates, moves and conses does to a store, as the interpreter does it (a move copies what
the register holds); `none` where a cons reads a register with no noun, where a move reads a register that is
not there, and for any other op. -/
def copS : List Pole → Regs → Option Regs
  | [], m => some m
  | Pole.imm n d :: K, m => copS K (HoonMap.put m d (some n))
  | Pole.mov s d :: K, m => (HoonMap.get m s).bind fun u => copS K (HoonMap.put m d u)
  | Pole.con h t d :: K, m =>
    (read h m).bind fun a => (read t m).bind fun b => copS K (HoonMap.put m d (some (Noun.cell a b)))
  | _ :: _, _ => none

theorem copS_append : ∀ (K1 K2 : List Pole) (m : Regs), copS (K1 ++ K2) m = (copS K1 m).bind (copS K2)
  | [], _, _ => rfl
  | p :: K1, K2, m => by
    cases p <;> simp only [List.cons_append, copS, Option.bind_none, copS_append K1 K2, Option.bind_assoc]

/-- The interpreter on such ops is `copS`. -/
theorem runOps_copS (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) : ∀ (K : List Pole) (m : Regs),
    (∀ p ∈ K, locP p = true) →
    runOps O scry st m tr K = (copS K m).map fun m3 => (Tone.zero (A 0), m3, tr, st)
  | [], m, _ => rfl
  | p :: K, m, h => by
    have hK : ∀ p ∈ K, locP p = true := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ih := fun m' => runOps_copS O scry st tr K m' hK
    have hp := h p (List.mem_cons_self ..)
    cases p with
    | imm n d => simp [runOps, execPole, localPole, store, copS, ih]
    | mov s d =>
      cases e : HoonMap.get m s with
      | none => simp [runOps, execPole, localPole, move, copS, e]
      | some u => simp [runOps, execPole, localPole, move, copS, e, ih]
    | con h' t d =>
      cases e1 : read h' m with
      | none => simp [runOps, execPole, localPole, copS, e1]
      | some a =>
        cases e2 : read t m with
        | none => simp [runOps, execPole, localPole, copS, e1, e2]
        | some b => simp [runOps, execPole, localPole, store, copS, e1, e2, ih]
    | _ => simp [locP] at hp

theorem copS_of_run (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) {K : List Pole} {m m3 : Regs}
    (hl : ∀ p ∈ K, locP p = true) (h : runOps O scry st m tr K = some (Tone.zero (A 0), m3, tr, st)) :
    copS K m = some m3 := by
  rw [runOps_copS O scry st tr K m hl] at h
  cases e : copS K m with
  | none => rw [e] at h; cases h
  | some z =>
    rw [e] at h
    have h' : some (Tone.zero (A 0), z, tr, st) = some (Tone.zero (A 0), m3, tr, st) := h
    cases h'; rfl

theorem run_of_copS (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) {K : List Pole} {m m3 : Regs}
    (hl : ∀ p ∈ K, locP p = true) (h : copS K m = some m3) :
    runOps O scry st m tr K = some (Tone.zero (A 0), m3, tr, st) := by
  rw [runOps_copS O scry st tr K m hl, h]; rfl

/-- Ops that do not name `r` commute with a put on `r`. -/
theorem copS_put (r : Nat) (x : Option Noun) : ∀ (K : List Pole) (m : Regs),
    (∀ p ∈ K, r ∉ Opt.poleRegs p) → copS K (HoonMap.put m r x) = (copS K m).map (HoonMap.put · r x)
  | [], _, _ => rfl
  | p :: K, m, h => by
    have hK : ∀ p ∈ K, r ∉ Opt.poleRegs p := fun p hp => h p (by simp [hp])
    have hp := h p (by simp)
    cases p with
    | imm n d =>
      have hd : r ≠ d := fun e => hp (by simp [Opt.poleRegs, e])
      simp only [copS]
      rw [put_comm m r d x _ hd]
      exact copS_put r x K _ hK
    | mov s d =>
      have hs : s ≠ r := fun e => hp (by simp [Opt.poleRegs, e])
      have hd : r ≠ d := fun e => hp (by simp [Opt.poleRegs, e])
      simp only [copS]
      rw [HoonMap.get_put, if_neg hs]
      cases HoonMap.get m s with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]
        rw [put_comm m r d x _ hd]
        exact copS_put r x K _ hK
    | con h' t d =>
      have hh : h' ≠ r := fun e => hp (by simp [Opt.poleRegs, e])
      have ht : t ≠ r := fun e => hp (by simp [Opt.poleRegs, e])
      have hd : r ≠ d := fun e => hp (by simp [Opt.poleRegs, e])
      simp only [copS]
      rw [read_put_ne m h' r x hh, read_put_ne m t r x ht]
      cases read h' m with
      | none => rfl
      | some a =>
        cases read t m with
        | none => rfl
        | some b =>
          simp only [Option.bind_some]
          rw [put_comm m r d x _ hd]
          exact copS_put r x K _ hK
    | _ => simp [copS]

/-- Such ops leave a register that they do not name as it is. -/
theorem copS_get : ∀ (K : List Pole) (m m2 : Regs), copS K m = some m2 → ∀ x, (∀ p ∈ K, x ∉ Opt.poleRegs p) →
    HoonMap.get m2 x = HoonMap.get m x
  | [], m, m2, h, x, _ => by cases h; rfl
  | p :: K, m, m2, h, x, hx => by
    have hK : ∀ p ∈ K, x ∉ Opt.poleRegs p := fun p hp => hx p (by simp [hp])
    have hp := hx p (by simp)
    cases p with
    | imm n d =>
      have hd : x ≠ d := fun e => hp (by simp [Opt.poleRegs, e])
      simp only [copS] at h
      rw [copS_get K _ m2 h x hK, HoonMap.get_put, if_neg hd]
    | mov s d =>
      have hd : x ≠ d := fun e => hp (by simp [Opt.poleRegs, e])
      simp only [copS] at h
      cases e : HoonMap.get m s with
      | none => rw [e] at h; cases h
      | some u =>
        rw [e] at h
        rw [copS_get K _ m2 h x hK, HoonMap.get_put, if_neg hd]
    | con h' t d =>
      have hd : x ≠ d := fun e => hp (by simp [Opt.poleRegs, e])
      simp only [copS] at h
      cases e1 : read h' m with
      | none => rw [e1] at h; cases h
      | some a =>
        rw [e1] at h
        cases e2 : read t m with
        | none => rw [e2] at h; cases h
        | some b =>
          rw [e2] at h
          rw [copS_get K _ m2 h x hK, HoonMap.get_put, if_neg hd]
    | _ => simp [copS] at h

/-- Such ops on two stores that agree below `N`, where they name registers below `N`. -/
theorem copS_agree {N : Nat} : ∀ (K : List Pole) (m m' : Regs), Agree N m m' →
    (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < N) → FRel N (copS K m) (copS K m')
  | [], _, _, h, _ => h
  | p :: K, m, m', h, hr => by
    have hK : ∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < N := fun p hp => hr p (by simp [hp])
    have hp := hr p (by simp)
    cases p with
    | imm n d =>
      simp only [copS]
      exact copS_agree K _ _ (h.put d _) hK
    | mov s d =>
      simp only [copS]
      rw [h s (hp s (by simp [Opt.poleRegs]))]
      cases HoonMap.get m s with
      | none => trivial
      | some u => exact copS_agree K _ _ (h.put d _) hK
    | con h' t d =>
      simp only [copS]
      rw [read_agree h (hp h' (by simp [Opt.poleRegs])), read_agree h (hp t (by simp [Opt.poleRegs]))]
      cases read h' m with
      | none => trivial
      | some a =>
        cases read t m with
        | none => trivial
        | some b => exact copS_agree K _ _ (h.put d _) hK
    | _ => simp [copS, FRel]

/-- One op goes past ops that name none of its registers. -/
theorem copS_swap1 (p : Pole) (hp : locP p = true) (M : List Pole)
    (hd : ∀ q ∈ M, ∀ z ∈ Opt.poleRegs p, z ∉ Opt.poleRegs q) (m : Regs) :
    copS (p :: M) m = copS (M ++ [p]) m := by
  rw [copS_append]
  cases p with
  | imm n d =>
    show copS M (HoonMap.put m d (some n)) = (copS M m).bind (copS [Pole.imm n d])
    rw [copS_put d _ M m (fun q hq => hd q hq d (by simp [Opt.poleRegs]))]
    cases copS M m <;> rfl
  | mov s d =>
    show (HoonMap.get m s).bind (fun u => copS M (HoonMap.put m d u)) = (copS M m).bind (copS [Pole.mov s d])
    have e : ∀ u, copS M (HoonMap.put m d u) = (copS M m).map (HoonMap.put · d u) := fun u =>
      copS_put d u M m (fun q hq => hd q hq d (by simp [Opt.poleRegs]))
    simp only [e]
    cases hM : copS M m with
    | none => cases HoonMap.get m s <;> rfl
    | some m1 =>
      have g := copS_get M m m1 hM s (fun q hq => hd q hq s (by simp [Opt.poleRegs]))
      show _ = (HoonMap.get m1 s).bind fun u => copS [] (HoonMap.put m1 d u)
      rw [g]
      cases HoonMap.get m s <;> rfl
  | con h t d =>
    show (read h m).bind (fun a => (read t m).bind fun b => copS M (HoonMap.put m d (some (Noun.cell a b)))) =
      (copS M m).bind (copS [Pole.con h t d])
    have e : ∀ u, copS M (HoonMap.put m d u) = (copS M m).map (HoonMap.put · d u) := fun u =>
      copS_put d u M m (fun q hq => hd q hq d (by simp [Opt.poleRegs]))
    simp only [e]
    cases hM : copS M m with
    | none => cases read h m <;> cases read t m <;> rfl
    | some m1 =>
      have g1 := read_congr (copS_get M m m1 hM h (fun q hq => hd q hq h (by simp [Opt.poleRegs])))
      have g2 := read_congr (copS_get M m m1 hM t (fun q hq => hd q hq t (by simp [Opt.poleRegs])))
      show _ = (read h m1).bind fun a => (read t m1).bind fun b => copS [] (HoonMap.put m1 d (some (Noun.cell a b)))
      rw [g1, g2]
      cases read h m <;> cases read t m <;> rfl
  | _ => simp [locP] at hp

/-- A list of ops goes past ops that name none of its registers. -/
theorem copS_swap : ∀ (c M : List Pole), (∀ p ∈ c, locP p = true) →
    (∀ p ∈ c, ∀ q ∈ M, ∀ z ∈ Opt.poleRegs p, z ∉ Opt.poleRegs q) → ∀ m, copS (c ++ M) m = copS (M ++ c) m
  | [], M, _, _, m => by simp
  | p :: c, M, hl, hd, m => by
    have ih := copS_swap c M (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (fun q hq => hd q (List.mem_cons_of_mem _ hq))
    have e1 : copS (p :: c ++ M) m = (copS [p] m).bind (copS (c ++ M)) := copS_append [p] (c ++ M) m
    have e2 : (copS [p] m).bind (copS (c ++ M)) = (copS [p] m).bind (copS (M ++ c)) := by
      congr 1; funext m'; exact ih m'
    have e3 : (copS [p] m).bind (copS (M ++ c)) = copS ((p :: M) ++ c) m := (copS_append [p] (M ++ c) m).symm
    have e4 : copS ((p :: M) ++ c) m = (copS (p :: M) m).bind (copS c) := copS_append _ _ _
    have e5 := copS_swap1 p (hl p (List.mem_cons_self ..)) M
      (fun q hq z hz => hd p (List.mem_cons_self ..) q hq z hz) m
    have e6 : copS ((M ++ [p]) ++ c) m = (copS (M ++ [p]) m).bind (copS c) := copS_append _ _ _
    rw [show M ++ p :: c = (M ++ [p]) ++ c by simp, e6, ← e5, ← e4]
    exact e1.trans (e2.trans e3)

theorem copS_mid (A B B' D : List Pole) (h : ∀ m, copS B m = copS B' m) (m : Regs) :
    copS (A ++ B ++ D) m = copS (A ++ B' ++ D) m := by
  have e : copS B = copS B' := funext h
  simp only [copS_append, e]

/-! ## 2. The form of the need that is edited -/

/-- The registers of a need below its own register. -/
def innerRegs : Need → List Nat
  | Need.pair p q => flattenNeed p ++ flattenNeed q
  | Need.both _ h t => flattenNeed h ++ flattenNeed t
  | Need.lax _ _ h t => flattenNeed h ++ flattenNeed t
  | _ => []

theorem inner_sub : ∀ (n : Need), ∀ z ∈ innerRegs n, z ∈ flattenNeed n
  | Need.none, _, h => by cases h
  | Need.this _, _, h => by cases h
  | Need.pair _ _, _, h => h
  | Need.both _ _ _, _, h => List.mem_cons_of_mem _ h
  | Need.lax _ _ _ _, _, h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- The shape of the need that `+must-at` gives, with 0 for a new register. -/
def mustS : Need → Need
  | Need.pair p q => Need.both 0 p q
  | Need.none => Need.this 0
  | Need.lax _ _ _ _ => Need.this 0
  | n => n

/-- The shapes of the halves that `+split-need` gives, with 0 for a new register. -/
def halfS : Need → Need × Need
  | Need.pair p q => (p, q)
  | Need.none => (Need.none, Need.none)
  | Need.this _ => (Need.this 0, Need.this 0)
  | Need.both _ h t => (mustS h, mustS t)
  | Need.lax _ _ h t => (h, t)

/-- **The form of the need that is edited**, from the form `fd` of the new part and the form `fr` of the edited
noun: at each step of the way to the axis, `splitForm` of the form of the half the way goes into and `fr`. -/
def intoForm (fd fr : Form) (axe : Nat) (ned : Need) : Form :=
  if _h : axe ≤ 1 then fd else
    if cap axe = 2 then splitForm (intoForm fd fr (mas axe) (halfS ned).1) fr ned
    else splitForm fr (intoForm fd fr (mas axe) (halfS ned).2) ned
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

theorem intoForm_eq (fd fr : Form) (axe : Nat) (ned : Need) :
    intoForm fd fr axe ned = if axe ≤ 1 then fd else
      if cap axe = 2 then splitForm (intoForm fd fr (mas axe) (halfS ned).1) fr ned
      else splitForm fr (intoForm fd fr (mas axe) (halfS ned).2) ned := by
  rw [intoForm]
  by_cases h : axe ≤ 1 <;> simp [h]

/-- Two needs that differ in their own register only. -/
inductive NSim : Need → Need → Prop
  | refl (n : Need) : NSim n n
  | this (a b : Nat) : NSim (Need.this a) (Need.this b)
  | both (a b : Nat) (h t : Need) : NSim (Need.both a h t) (Need.both b h t)

theorem splitForm_sim (f1 f2 : Form) {n n' : Need} (h : NSim n n') : splitForm f1 f2 n = splitForm f1 f2 n' := by
  cases h <;> rfl

theorem halfS_sim {n n' : Need} (h : NSim n n') : halfS n = halfS n' := by
  cases h <;> rfl

theorem intoForm_sim (fd fr : Form) (axe : Nat) {n n' : Need} (h : NSim n n') :
    intoForm fd fr axe n = intoForm fd fr axe n' := by
  have e2 := fun f1 f2 => splitForm_sim f1 f2 h
  rw [intoForm_eq fd fr axe n, intoForm_eq fd fr axe n', halfS_sim h]
  simp only [e2]

theorem MustL.sim {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh) :
    NSim nh (mustS h) := by
  cases M with
  | both _ h t => exact NSim.refl _
  | this _ => exact NSim.refl _
  | pair p q _ hw => exact NSim.both _ _ _ _
  | none _ hw => exact NSim.this _ _
  | lax g r h t _ hw => exact NSim.this _ _

theorem SplitL.halfS {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K) :
    NSim nh (halfS ned).1 ∧ NSim nt (halfS ned).2 := by
  cases S with
  | pair _ _ => exact ⟨NSim.refl _, NSim.refl _⟩
  | none => exact ⟨NSim.refl _, NSim.refl _⟩
  | this r h t hh ht hne => exact ⟨NSim.this _ _, NSim.this _ _⟩
  | both r mh mt hne => exact ⟨mh.sim, mt.sim⟩
  | lax g r _ _ => exact ⟨NSim.refl _, NSim.refl _⟩

theorem MustL.loc {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh) :
    ∀ p ∈ Kh, locP p = true := by
  intro p hp
  cases M with
  | both _ h t => cases hp
  | this _ => cases hp
  | pair p q _ hw => cases hp
  | none _ hw => cases hp
  | lax g r h t _ hw =>
    simp only [laxWholeOps, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | rfl | ⟨y, _, rfl⟩ <;> rfl

theorem SplitL.loc {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K) :
    ∀ p ∈ K, locP p = true := by
  intro p hp
  cases S with
  | pair _ _ => cases hp
  | none => cases hp
  | this r h t hh ht hne => rw [List.mem_singleton.1 hp]; rfl
  | both r mh mt hne =>
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · rcases List.mem_append.1 hp with hp | hp
      · exact mt.loc p hp
      · exact mh.loc p hp
  | lax g r _ _ =>
    simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl

theorem MustL.laxIn {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hl : laxIn false h = true) : laxIn false nh = true := by
  cases M with
  | both _ h t => exact hl
  | this _ => rfl
  | pair p q _ hw => exact hl
  | none _ hw => rfl
  | lax g r h t _ hw => rfl

theorem SplitL.laxH {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K)
    (hl : laxIn false ned = true) : laxIn false nh = true ∧ laxIn false nt = true := by
  cases S with
  | pair _ _ => simpa [laxIn] using hl
  | none => exact ⟨rfl, rfl⟩
  | this r h t hh ht hne => exact ⟨rfl, rfl⟩
  | @both r h t _ _ hr tl Kh Kt mh mt hne =>
    have : laxIn false h = true ∧ laxIn false t = true := by simpa [laxIn] using hl
    exact ⟨mh.laxIn this.1, mt.laxIn this.2⟩
  | lax g r _ _ =>
    have : laxIn true nh = true ∧ laxIn true nt = true := by simpa [laxIn] using hl
    exact ⟨laxIn_mono _ this.1, laxIn_mono _ this.2⟩

theorem MustL.inner {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh) :
    ∀ z ∈ innerRegs nh, z ∈ flattenNeed h := by
  intro z hz
  cases M with
  | both _ h t => exact inner_sub _ z hz
  | this _ => cases hz
  | pair p q _ hw => exact hz
  | none _ hw => cases hz
  | lax g r h t _ hw => cases hz

theorem SplitL.inner {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K) :
    (∀ z ∈ innerRegs nh, z ∈ innerRegs ned) ∧ (∀ z ∈ innerRegs nt, z ∈ innerRegs ned) := by
  cases S with
  | pair _ _ =>
    exact ⟨fun z hz => List.mem_append_left _ (inner_sub _ z hz), fun z hz => List.mem_append_right _ (inner_sub _ z hz)⟩
  | none => exact ⟨fun z hz => (by cases hz), fun z hz => (by cases hz)⟩
  | this r h t hh ht hne => exact ⟨fun z hz => (by cases hz), fun z hz => (by cases hz)⟩
  | both r mh mt hne =>
    exact ⟨fun z hz => List.mem_append_left _ (mh.inner z hz), fun z hz => List.mem_append_right _ (mt.inner z hz)⟩
  | lax g r _ _ =>
    exact ⟨fun z hz => List.mem_append_left _ (inner_sub _ z hz), fun z hz => List.mem_append_right _ (inner_sub _ z hz)⟩

theorem flatten_consNeed (a b : Need) : flattenNeed (consNeed a b) = flattenNeed a ++ flattenNeed b := by
  unfold consNeed
  split
  · rename_i h
    rw [h.1, h.2]; rfl
  · rfl

theorem side_perm (h : Bool) (a off : Need) :
    (flattenNeed (Comp.side h a off)).Perm (flattenNeed a ++ flattenNeed off) := by
  unfold Comp.side
  cases h
  · rw [if_neg Bool.false_ne_true, flatten_consNeed]; exact List.perm_append_comm
  · rw [if_pos rfl, flatten_consNeed]

theorem fillNeed_consNeed (f : Form) (p q : Need) (a b : Noun) (m : Regs) :
    fillNeed f (consNeed p q) (Noun.cell a b) m = (fillNeed f p a m).bind (fillNeed f q b) := by
  unfold consNeed
  split
  · rename_i h
    rw [h.1, h.2]; rfl
  · rfl

/-! ## 3. `+into-need` along the way to the axis, with `%lax` -/

/-- `+into-need` (Hoon line 6366) along the way to the axis, for any need.  `IntoL N M axe ned nd sibs C Mu`: the
counter of registers goes from `N` to `M`; `nd` is the need of the new part; `sibs` are the siblings of the way,
top down; `C` are the ops kept to the end of the walk (`con`, `+lax-parts`), those of a deeper step in front;
`Mu` are the ops of `+must-at` (`+lax-whole`), which stand behind `C` in the block.  Every step is a step of
`+split-need` (`SplitL`) whose ops are `c ++ mm`. -/
inductive IntoL : Nat → Nat → Nat → Need → Need → List (Bool × Need) → List Pole → List Pole → Prop
  | stop (N axe : Nat) (ned : Need) : axe ≤ 1 → IntoL N N axe ned ned [] [] []
  | step (N N1 M axe : Nat) (hb : Bool) (ned nh nt : Need) (c mm : List Pole) (nd : Need)
      (sibs : List (Bool × Need)) (C Mu : List Pole) : 2 ≤ axe → hb = decide (cap axe = 2) →
      SplitL N ned nh nt (c ++ mm) → N ≤ N1 → (flattenNeed nh ++ flattenNeed nt).Nodup →
      (∀ z ∈ flattenNeed nh ++ flattenNeed nt, z < N1) →
      (∀ p ∈ c ++ mm, ∀ z ∈ Opt.poleRegs p, z < N1) →
      (∀ p ∈ c, ∀ z ∈ Opt.poleRegs p, z ∉ innerRegs nh ∧ z ∉ innerRegs nt) →
      (∀ q ∈ mm, ∀ z ∈ Opt.poleRegs q, N ≤ z ∨ z ∈ innerRegs ned) →
      IntoL N1 M (mas axe) (if hb then nh else nt) nd sibs C Mu →
      IntoL N M axe ned nd ((hb, if hb then nt else nh) :: sibs) (C ++ c) (Mu ++ mm)

/-- What `+into-need` leaves: the two needs name registers of the need or new ones, none twice; the ops are
immediates, moves and conses on such registers; the ops of `+must-at` name new registers and registers below
the own register of the need. -/
theorem IntoL.facts : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {C Mu : List Pole},
    IntoL N M axe ned nd sibs C Mu → (flattenNeed ned).Nodup → (∀ z ∈ flattenNeed ned, z < N) →
    N ≤ M ∧ (flattenNeed nd ++ flattenNeed (rollSibs sibs)).Nodup ∧
    (∀ z ∈ flattenNeed nd ++ flattenNeed (rollSibs sibs), z < M ∧ (z ∈ flattenNeed ned ∨ N ≤ z)) ∧
    (∀ p ∈ C ++ Mu, locP p = true ∧ ∀ z ∈ Opt.poleRegs p, z < M ∧ (z ∈ flattenNeed ned ∨ N ≤ z)) ∧
    (∀ q ∈ Mu, ∀ z ∈ Opt.poleRegs q, N ≤ z ∨ z ∈ innerRegs ned) := by
  intro N M axe ned nd sibs C Mu I
  induction I with
  | stop N axe ned h1 =>
    intro hnd hreg
    refine ⟨Nat.le_refl _, ?_, fun z hz => ?_, fun p hp => (by cases hp), fun q hq => (by cases hq)⟩
    · show (flattenNeed ned ++ []).Nodup
      rw [List.append_nil]; exact hnd
    · have hz' : z ∈ flattenNeed ned ++ [] := hz
      rw [List.append_nil] at hz'
      exact ⟨hreg z hz', Or.inl hz'⟩
  | step N N1 M axe hb ned nh nt c mm nd sibs C Mu h2 eh S hN hnd' hregs hK hc hm I ih =>
    intro hnd hreg
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
    have hcont : (flattenNeed (if hb then nh else nt)).Nodup ∧ (∀ z ∈ flattenNeed (if hb then nh else nt), z < N1) ∧
        (∀ z ∈ flattenNeed (if hb then nh else nt), z ∈ flattenNeed ned ∨ N ≤ z) ∧
        (∀ z ∈ innerRegs (if hb then nh else nt), z ∈ innerRegs ned) ∧
        (flattenNeed (if hb then nt else nh)).Nodup ∧
        (∀ z ∈ flattenNeed (if hb then nt else nh), z < N1 ∧ (z ∈ flattenNeed ned ∨ N ≤ z) ∧
          z ∉ flattenNeed (if hb then nh else nt)) := by
      cases hb
      · exact ⟨n2, fun z hz => hregs z (List.mem_append_right _ hz), fun z hz => S.regs z (List.mem_append_right _ hz),
          S.inner.2, n1, fun z hz => ⟨hregs z (List.mem_append_left _ hz), S.regs z (List.mem_append_left _ hz),
            fun h' => n3 z hz z h' rfl⟩⟩
      · exact ⟨n1, fun z hz => hregs z (List.mem_append_left _ hz), fun z hz => S.regs z (List.mem_append_left _ hz),
          S.inner.1, n2, fun z hz => ⟨hregs z (List.mem_append_right _ hz), S.regs z (List.mem_append_right _ hz),
            fun h' => n3 z h' z hz rfl⟩⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcont
    obtain ⟨f1, f2, f3, f4, f5⟩ := ih c1 c2
    have conv : ∀ z, z < M ∧ (z ∈ flattenNeed (if hb then nh else nt) ∨ N1 ≤ z) →
        z < M ∧ (z ∈ flattenNeed ned ∨ N ≤ z) :=
      fun z hz => ⟨hz.1, hz.2.elim (c3 z) (fun h1 => Or.inr (Nat.le_trans hN h1))⟩
    have hperm : (flattenNeed nd ++ flattenNeed (rollSibs ((hb, if hb then nt else nh) :: sibs))).Perm
        ((flattenNeed nd ++ flattenNeed (rollSibs sibs)) ++ flattenNeed (if hb then nt else nh)) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ (side_perm hb (rollSibs sibs) _)
    refine ⟨Nat.le_trans hN f1, hperm.nodup_iff.2 (List.nodup_append.2 ⟨f2, c5, fun a ha b hb' e => ?_⟩),
      fun z hz => ?_, fun p hp => ?_, fun q hq z hz => ?_⟩
    · subst e
      obtain ⟨_, h3⟩ := f3 a ha
      obtain ⟨h4, _, h5⟩ := c6 a hb'
      rcases h3 with h3 | h3
      · exact h5 h3
      · omega
    · rcases List.mem_append.1 (hperm.mem_iff.1 hz) with hz | hz
      · exact conv z (f3 z hz)
      · obtain ⟨h4, h5, _⟩ := c6 z hz
        exact ⟨by omega, h5⟩
    · have hp' : p ∈ C ++ Mu ∨ p ∈ c ++ mm := by
        simp only [List.mem_append] at hp ⊢
        rcases hp with (hp | hp) | (hp | hp)
        · exact Or.inl (Or.inl hp)
        · exact Or.inr (Or.inl hp)
        · exact Or.inl (Or.inr hp)
        · exact Or.inr (Or.inr hp)
      rcases hp' with hp' | hp'
      · exact ⟨(f4 p hp').1, fun z hz => conv z ((f4 p hp').2 z hz)⟩
      · exact ⟨S.loc p hp', fun z hz => ⟨by have := hK p hp' z hz; omega, S.kregs p hp' z hz⟩⟩
    · rcases List.mem_append.1 hq with hq | hq
      · rcases f5 q hq z hz with h' | h'
        · exact Or.inl (by omega)
        · exact Or.inr (c4 z h')
      · exact hm q hq z hz

set_option maxHeartbeats 1600000 in
/-- **`+into-need` on one store.**  For the noun `x` that is `r` with `d` at `axe`: the need about `x`, in the
form `intoForm fd fr`, against the need of the new part about `d` in the form `fd` and the need of the edited
noun about `r` in the form `fr`, and then the ops.  Where the need cannot be filled the two cannot; where it can,
they can, the ops end with `[%0 ~]`, and the store agrees below `N` with the store of the need. -/
theorem IntoL.sem (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (fd fr : Form) :
    ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {C Mu : List Pole},
    IntoL N M axe ned nd sibs C Mu → (flattenNeed ned).Nodup → (∀ z ∈ flattenNeed ned, z < N) →
    laxIn false ned = true → ∀ (x d r : Noun), edit? axe d r = some x → ∀ (m : Regs),
    (fillNeed (intoForm fd fr axe ned) ned x m = Option.none →
      (fillNeed fd nd d m).bind (fillNeed fr (rollSibs sibs) r) = Option.none) ∧
    ∀ m2, fillNeed (intoForm fd fr axe ned) ned x m = some m2 →
      ∃ m2' m3', (fillNeed fd nd d m).bind (fillNeed fr (rollSibs sibs) r) = some m2' ∧
        runOps O scry st m2' tr (C ++ Mu) = some (Tone.zero (A 0), m3', tr, st) ∧ Agree N m2 m3' := by
  intro N M axe ned nd sibs C Mu I
  induction I with
  | stop N axe ned h1 =>
    intro hnd hlt hlax x d r he m
    have hx : x = d := by
      rcases (by omega : axe = 0 ∨ axe = 1) with rfl | rfl
      · rw [edit?_zero] at he; cases he
      · rw [edit?_one] at he; exact (Option.some.inj he).symm
    have e : ∀ y : Option Regs, y.bind (fillNeed fr (rollSibs []) r) = y := fun y => by cases y <;> rfl
    rw [intoForm_eq, if_pos h1, e, hx]
    exact ⟨fun e' => e', fun m2 e' => ⟨m2, m2, e', rfl, Agree.refl _ _⟩⟩
  | step N N1 M axe hb ned nh nt c mm nd sibs C Mu h2 eh S hN hnd' hregs hK hc hm I ih =>
    intro hnd hlt hlax x d r he m
    obtain ⟨lxh, lxt⟩ := S.laxH hlax
    obtain ⟨sh, st'⟩ := S.halfS
    obtain ⟨hnh, hnt, hdj⟩ := List.nodup_append.1 hnd'
    have locK0 := S.loc
    have locc : ∀ p ∈ c, locP p = true := fun p hp => locK0 p (List.mem_append_left _ hp)
    cases r with
    | atom n => rw [edit?_cap h2] at he; cases he
    | cell a b =>
      rw [edit?_cap h2] at he
      have he' : (if cap axe = 2 then (edit? (mas axe) d a).map (Noun.cell · b) else (edit? (mas axe) d b).map (Noun.cell a ·)) =
          some x := he
      cases hb with
      | true =>
        have hcap : cap axe = 2 := of_decide_eq_true eh.symm
        rw [if_pos hcap] at he'
        cases hea : edit? (mas axe) d a with
        | none => rw [hea] at he'; cases he'
        | some a' =>
          rw [hea] at he'
          have hx : Noun.cell a' b = x := Option.some.inj he'
          subst hx
          have I' : IntoL N1 M (mas axe) nh nd sibs C Mu := I
          have hnhb : ∀ z ∈ flattenNeed nh, z < N1 := fun z hz => hregs z (List.mem_append_left _ hz)
          have ih' := ih hnh hnhb lxh a' d a hea
          obtain ⟨g1, g2, g3, g4, g5⟩ := I'.facts hnh hnhb
          have eF : intoForm fd fr axe ned = splitForm (intoForm fd fr (mas axe) nh) fr ned := by
            rw [intoForm_eq, if_neg (by omega), if_pos hcap, intoForm_sim fd fr (mas axe) sh]
          rw [eF]
          obtain ⟨s1, s2⟩ := S.sem hnd hlt hlax (intoForm fd fr (mas axe) nh) fr a' b O scry st tr m
          have eN : (fillNeed fd nd d m).bind (fillNeed fr (rollSibs ((true, nt) :: sibs)) (Noun.cell a b)) =
              ((fillNeed fd nd d m).bind (fillNeed fr (rollSibs sibs) a)).bind (fillNeed fr nt b) := by
            rw [Option.bind_assoc]; congr 1; funext m1; exact fillNeed_consNeed fr _ _ a b m1
          rw [if_pos rfl, eN]
          refine ⟨fun e => ?_, fun m2 e => ?_⟩
          · have s1' := s1 e
            cases e1 : fillNeed (intoForm fd fr (mas axe) nh) nh a' m with
            | none => rw [(ih' m).1 e1]; rfl
            | some ma =>
              rw [e1] at s1'
              have hf : fits nt b = false := fits_false_of_fill s1'
              cases (fillNeed fd nd d m).bind (fillNeed fr (rollSibs sibs) a) with
              | none => rfl
              | some mb => exact fillNeed_none_of hf
          · obtain ⟨m2'', m3'', f1, f2, f3⟩ := s2 m2 e
            cases e1 : fillNeed (intoForm fd fr (mas axe) nh) nh a' m with
            | none => rw [e1] at f1; cases f1
            | some ma =>
              rw [e1] at f1
              have f1' : fillNeed fr nt b ma = some m2'' := f1
              obtain ⟨mb, mc, i1, i2, i3⟩ := (ih' m).2 ma e1
              obtain ⟨md, emd⟩ := fillNeed_some_of fr mb (fits_of_fill f1')
              have locK' : ∀ p ∈ C ++ Mu, locP p = true := fun p hp => (g4 p hp).1
              have cK' : copS (C ++ Mu) mb = some mc := copS_of_run O scry st tr locK' i2
              have hcomm : (fillNeed fr nt b mb).bind (copS (C ++ Mu)) =
                  (copS (C ++ Mu) mb).bind (fillNeed fr nt b) :=
                fillNeed_comm fr (copS (C ++ Mu)) nt b mb (fun r' hr' x' m' =>
                  copS_put r' x' (C ++ Mu) m' (fun p hp hz => by
                    rcases (g4 p hp).2 r' hz with ⟨_, h3 | h3⟩
                    · exact hdj r' h3 r' hr' rfl
                    · have := hregs r' (List.mem_append_right _ hr'); omega))
              rw [emd, cK'] at hcomm
              have hcomm' : copS (C ++ Mu) md = fillNeed fr nt b mc := hcomm
              have hfr := FRel.fillNeed fr nt b i3
              rw [f1'] at hfr
              obtain ⟨me, eme, hAe⟩ := FRel.some_left hfr
              have cK0 : copS (c ++ mm) m2'' = some m3'' := copS_of_run O scry st tr locK0 f2
              have hfr2 := copS_agree (c ++ mm) m2'' me hAe hK
              rw [cK0] at hfr2
              obtain ⟨m3e, e3e, hA3⟩ := FRel.some_left hfr2
              have tot : copS ((C ++ Mu) ++ (c ++ mm)) md = some m3e := by
                rw [copS_append, hcomm', eme]; exact e3e
              have swap := copS_mid C (c ++ Mu) (Mu ++ c) mm (copS_swap c Mu locc (fun p hp q hq z hz hz' => by
                have h3 := hK p (List.mem_append_left _ hp) z hz
                rcases g5 q hq z hz' with h4 | h4
                · omega
                · exact (hc p hp z hz).1 h4)) md
              refine ⟨md, m3e, ?_, ?_, f3.trans (hA3.le hN)⟩
              · rw [i1]; exact emd
              · refine run_of_copS O scry st tr (fun p hp => ?_) ?_
                · simp only [List.mem_append] at hp
                  rcases hp with (hp | hp) | (hp | hp)
                  · exact locK' p (List.mem_append_left _ hp)
                  · exact locK0 p (List.mem_append_left _ hp)
                  · exact locK' p (List.mem_append_right _ hp)
                  · exact locK0 p (List.mem_append_right _ hp)
                · rw [show (C ++ c) ++ (Mu ++ mm) = C ++ (c ++ Mu) ++ mm by simp, swap,
                    show C ++ (Mu ++ c) ++ mm = (C ++ Mu) ++ (c ++ mm) by simp]
                  exact tot
      | false =>
        have hcap : ¬ cap axe = 2 := of_decide_eq_false eh.symm
        rw [if_neg hcap] at he'
        cases heb : edit? (mas axe) d b with
        | none => rw [heb] at he'; cases he'
        | some b' =>
          rw [heb] at he'
          have hx : Noun.cell a b' = x := Option.some.inj he'
          subst hx
          have I' : IntoL N1 M (mas axe) nt nd sibs C Mu := I
          have hntb : ∀ z ∈ flattenNeed nt, z < N1 := fun z hz => hregs z (List.mem_append_right _ hz)
          have ih' := ih hnt hntb lxt b' d b heb
          obtain ⟨g1, g2, g3, g4, g5⟩ := I'.facts hnt hntb
          have eF : intoForm fd fr axe ned = splitForm fr (intoForm fd fr (mas axe) nt) ned := by
            rw [intoForm_eq, if_neg (by omega), if_neg hcap, intoForm_sim fd fr (mas axe) st']
          rw [eF]
          obtain ⟨s1, s2⟩ := S.sem hnd hlt hlax fr (intoForm fd fr (mas axe) nt) a b' O scry st tr m
          have eN : (fillNeed fd nd d m).bind (fillNeed fr (rollSibs ((false, nh) :: sibs)) (Noun.cell a b)) =
              (fillNeed fr nh a m).bind (fun ma => (fillNeed fd nd d ma).bind (fillNeed fr (rollSibs sibs) b)) := by
            have e0 : fillNeed fr (rollSibs ((false, nh) :: sibs)) (Noun.cell a b) =
                fun m1 => (fillNeed fr nh a m1).bind (fillNeed fr (rollSibs sibs) b) :=
              funext fun m1 => fillNeed_consNeed fr nh (rollSibs sibs) a b m1
            have e1 : (fillNeed fd nd d m).bind (fillNeed fr nh a) = (fillNeed fr nh a m).bind (fillNeed fd nd d) :=
              fillNeed_comm fd (fillNeed fr nh a) nd d m (fun r' hr' x' m' =>
                fillNeed_put fr r' x' nh a m' (fun hin => by
                  rcases (g3 r' (List.mem_append_left _ hr')).2 with h3 | h3
                  · exact hdj r' hin r' h3 rfl
                  · have := hregs r' (List.mem_append_left _ hin); omega))
            rw [e0, ← Option.bind_assoc, e1, Option.bind_assoc]
          rw [if_neg Bool.false_ne_true, eN]
          refine ⟨fun e => ?_, fun m2 e => ?_⟩
          · have s1' := s1 e
            cases e1 : fillNeed fr nh a m with
            | none => rfl
            | some ma =>
              rw [e1] at s1'
              exact (ih' ma).1 s1'
          · obtain ⟨m2'', m3'', f1, f2, f3⟩ := s2 m2 e
            cases e1 : fillNeed fr nh a m with
            | none => rw [e1] at f1; cases f1
            | some ma =>
              rw [e1] at f1
              obtain ⟨mb, mc, i1, i2, i3⟩ := (ih' ma).2 m2'' f1
              have locK' : ∀ p ∈ C ++ Mu, locP p = true := fun p hp => (g4 p hp).1
              have cK' : copS (C ++ Mu) mb = some mc := copS_of_run O scry st tr locK' i2
              have cK0 : copS (c ++ mm) m2'' = some m3'' := copS_of_run O scry st tr locK0 f2
              have hfr2 := copS_agree (c ++ mm) m2'' mc i3 hK
              rw [cK0] at hfr2
              obtain ⟨m3e, e3e, hA3⟩ := FRel.some_left hfr2
              have tot : copS ((C ++ Mu) ++ (c ++ mm)) mb = some m3e := by
                rw [copS_append, cK']; exact e3e
              have swap := copS_mid C (c ++ Mu) (Mu ++ c) mm (copS_swap c Mu locc (fun p hp q hq z hz hz' => by
                have h3 := hK p (List.mem_append_left _ hp) z hz
                rcases g5 q hq z hz' with h4 | h4
                · omega
                · exact (hc p hp z hz).2 h4)) mb
              refine ⟨mb, m3e, i1, ?_, f3.trans (hA3.le hN)⟩
              refine run_of_copS O scry st tr (fun p hp => ?_) ?_
              · simp only [List.mem_append] at hp
                rcases hp with (hp | hp) | (hp | hp)
                · exact locK' p (List.mem_append_left _ hp)
                · exact locK0 p (List.mem_append_left _ hp)
                · exact locK' p (List.mem_append_right _ hp)
                · exact locK0 p (List.mem_append_right _ hp)
              · rw [show (C ++ c) ++ (Mu ++ mm) = C ++ (c ++ Mu) ++ mm by simp, swap,
                  show C ++ (Mu ++ c) ++ mm = (C ++ Mu) ++ (c ++ mm) by simp]
                exact tot

end Formalization.SkaModel.RunSpec
