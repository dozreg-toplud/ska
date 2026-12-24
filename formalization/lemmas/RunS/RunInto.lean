import lemmas.RunS.RunSplit

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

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
variable {gul : Noun}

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

/- `innerRegs` (the registers of a need below its own register) is defined in `RunEntDef.lean` since the
thirty-fourth run: (BOND-POS) of `RunHop.lean` reads it. -/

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

/-! ## 4. The model's arms give the relation -/

/-- The register of `+must-at` is not below the own register of the new need. -/
theorem MustL.top {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh)
    (hnd : (flattenNeed h).Nodup) (hlt : ∀ z ∈ flattenNeed h, z < N) : hr ∉ innerRegs nh := by
  cases M with
  | both _ h t =>
    simp only [flattenNeed] at hnd
    exact (List.nodup_cons.1 hnd).1
  | this _ => exact fun h' => (by cases h')
  | pair p q _ hw =>
    intro h'
    have := hlt hr h'
    omega
  | none _ hw => exact fun h' => (by cases h')
  | lax g r h t _ hw => exact fun h' => (by cases h')

set_option maxHeartbeats 1600000 in
/-- **The loop of `+into-need`** (Hoon line 6366) on any need, in a state that emits code: `IntoL`, the need of
the edited noun is `rollTack` of the siblings, and in front of the body of the block `o` stand the ops kept to
the end, then those given to the loop, then those of `+must-at`. -/
theorem intoLoop_specL (o : Nat) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole)
    (g g' : Gen TM) (nd nr : Need), intoLoop o axe ned tack ops g = some ((nd, nr), g') → g.drop = false →
    (flattenNeed ned).Nodup → (∀ r ∈ flattenNeed ned, r < g.re) →
    ∃ sibs C Mu, IntoL g.re g'.re axe ned nd sibs C Mu ∧ nr = rollTack (sibs.reverse ++ tack) ∧
      Prep (fun x => if x = o then C ++ ops ++ Mu else []) g g' := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned tack ops g g' nd nr h hd hnd hreg
    have pnil : Prep (fun x => if x = o then ([] : List Pole) else []) g g :=
      (Prep.refl g).congr (fun y => by split <;> rfl)
    by_cases h1 : axe ≤ 1
    · unfold intoLoop at h
      rw [dif_pos h1] at h
      obtain ⟨u, g1, e1, h⟩ := bindC_some h
      have h' : some ((ned, rollTack tack), g1) = some ((nd, nr), g') := h
      cases h'
      have hre : g'.re = g.re := addOps_re e1
      refine ⟨[], [], [], ?_, rfl,
        (prep_addOps g g' o ops hd e1).congr (fun y => by by_cases hy : y = o <;> simp [hy])⟩
      rw [hre]; exact IntoL.stop _ _ _ h1
    · have h2 : 2 ≤ axe := by omega
      unfold intoLoop at h
      rw [dif_neg h1] at h
      have fin : ∀ (hb : Bool) (nh nt : Need) (c mm : List Pole) (g2 : Gen TM), hb = decide (cap axe = 2) →
          SplitL g.re ned nh nt (c ++ mm) → Prep (fun x => if x = o then mm else []) g g2 →
          (flattenNeed nh ++ flattenNeed nt).Nodup → (∀ z ∈ flattenNeed nh ++ flattenNeed nt, z < g2.re) →
          (∀ p ∈ c ++ mm, ∀ z ∈ Opt.poleRegs p, z < g2.re) →
          (∀ p ∈ c, ∀ z ∈ Opt.poleRegs p, z ∉ innerRegs nh ∧ z ∉ innerRegs nt) →
          (∀ q ∈ mm, ∀ z ∈ Opt.poleRegs q, g.re ≤ z ∨ z ∈ innerRegs ned) →
          intoLoop o (mas axe) (if hb then nh else nt) ((hb, if hb then nt else nh) :: tack) (c ++ ops) g2 =
            some ((nd, nr), g') →
          ∃ sibs C Mu, IntoL g.re g'.re axe ned nd sibs C Mu ∧ nr = rollTack (sibs.reverse ++ tack) ∧
            Prep (fun x => if x = o then C ++ ops ++ Mu else []) g g' := by
        intro hb nh nt c mm g2 ehb S P1 hnd' hregs hK hc hm hrun
        have hd2 : g2.drop = false := by rw [P1.drop]; exact hd
        obtain ⟨sibs, C, Mu, I, enr, hp⟩ := ih (mas axe) (mas_lt axe h2) (if hb then nh else nt) _ _ g2 g' nd nr
          hrun hd2
          (by
            cases hb
            · exact (List.nodup_append.1 hnd').2.1
            · exact (List.nodup_append.1 hnd').1)
          (fun r hr => by
            cases hb
            · exact hregs r (List.mem_append_right _ hr)
            · exact hregs r (List.mem_append_left _ hr))
        refine ⟨(hb, if hb then nt else nh) :: sibs, C ++ c, Mu ++ mm,
          IntoL.step _ g2.re _ _ hb _ nh nt c mm _ _ _ _ h2 ehb S P1.re_le hnd' hregs hK hc hm I, ?_, ?_⟩
        · rw [enr, List.reverse_cons, List.append_assoc]; rfl
        · exact (P1.trans hp).congr (fun y => by by_cases hy : y = o <;> simp [hy])
      cases ned with
      | none =>
        have h' : intoLoop o (mas axe) Need.none ((decide (cap axe = 2), Need.none) :: tack) ops g =
            some ((nd, nr), g') := h
        refine fin (decide (cap axe = 2)) Need.none Need.none [] [] g rfl SplitL.none pnil
          List.nodup_nil (fun r hr => by cases hr) (fun p hp => by cases hp) (fun p hp => by cases hp)
          (fun p hp => by cases hp) ?_
        revert h'; generalize decide (cap axe = 2) = hb; intro h'
        cases hb <;> exact h'
      | pair p q =>
        simp only [flattenNeed] at hnd hreg
        exact fin (decide (cap axe = 2)) p q [] [] g rfl (SplitL.pair p q) pnil hnd hreg
          (fun p hp => by cases hp) (fun p hp => by cases hp) (fun p hp => by cases hp) h
      | lax g0 r0 hh t =>
        simp only [flattenNeed] at hnd hreg
        obtain ⟨hg0, hnd1⟩ := List.nodup_cons.1 hnd
        obtain ⟨hr0, hnd2⟩ := List.nodup_cons.1 hnd1
        have hin : ∀ p ∈ laxPartsOps g0 r0, ∀ z ∈ Opt.poleRegs p, z = g0 ∨ z = r0 := by
          intro p hp z hz
          simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact Or.inl (by simpa [Opt.poleRegs] using hz)
          · exact Or.inr (by simpa [Opt.poleRegs] using hz)
        have hout : ∀ z, z = g0 ∨ z = r0 → z ∉ flattenNeed hh ++ flattenNeed t := by
          intro z hz hin'
          rcases hz with rfl | rfl
          · exact hg0 (List.mem_cons_of_mem _ hin')
          · exact hr0 hin'
        refine fin (decide (cap axe = 2)) hh t (laxPartsOps g0 r0) [] g rfl ?_ pnil hnd2
          (fun z hz => hreg z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) (fun p hp z hz => ?_)
          (fun p hp z hz => ?_) (fun p hp => by cases hp) h
        · rw [List.append_nil]; exact SplitL.lax g0 r0 hh t
        · rw [List.append_nil] at hp
          rcases hin p hp z hz with rfl | rfl
          · exact hreg _ (List.mem_cons_self ..)
          · exact hreg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · have ho := hout z (hin p hp z hz)
          exact ⟨fun h' => ho (List.mem_append_left _ (inner_sub _ z h')),
            fun h' => ho (List.mem_append_right _ (inner_sub _ z h'))⟩
      | this r =>
        obtain ⟨l, g1, e1, h⟩ := bindC_some h
        have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (l, g1) := e1
        cases e1'
        obtain ⟨r', g2, e2, h⟩ := bindC_some h
        have e2' : some (g.re + 1, ({ g with re := g.re + 1 + 1 } : Gen TM)) = some (r', g2) := e2
        cases e2'
        have hrN : r < g.re := hreg r (by simp [flattenNeed])
        have h' : intoLoop o (mas axe) (Need.this (if decide (cap axe = 2) then g.re else g.re + 1))
            ((decide (cap axe = 2), Need.this (if decide (cap axe = 2) then g.re + 1 else g.re)) :: tack)
            (Pole.con g.re (g.re + 1) r :: ops) ({ g with re := g.re + 1 + 1 } : Gen TM) =
            some ((nd, nr), g') := h
        have P1 : Prep (fun x => if x = o then ([] : List Pole) else []) g ({ g with re := g.re + 1 + 1 } : Gen TM) :=
          (Prep.re g _ (by omega)).congr (fun y => by split <;> rfl)
        refine fin (decide (cap axe = 2)) (Need.this g.re) (Need.this (g.re + 1)) [Pole.con g.re (g.re + 1) r] []
          ({ g with re := g.re + 1 + 1 } : Gen TM) rfl (SplitL.this r _ _ (Nat.le_refl _) (by omega) (by omega))
          P1 (by simp [flattenNeed]) (fun x hx => ?_) (fun p hp x hx => ?_)
          (fun p hp z hz => ⟨by simp [innerRegs], by simp [innerRegs]⟩) (fun p hp => by cases hp) ?_
        · simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hx
          show x < g.re + 1 + 1
          rcases hx with rfl | rfl <;> omega
        · rw [List.append_nil, List.mem_singleton] at hp
          rw [hp] at hx
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          show x < g.re + 1 + 1
          rcases hx with rfl | rfl | rfl <;> omega
        · revert h'; generalize decide (cap axe = 2) = hb; intro h'
          cases hb <;> exact h'
      | both r h0 t0 =>
        obtain ⟨⟨hr, nh0⟩, g1, e1, h⟩ := bindC_some h
        obtain ⟨⟨tl, nt0⟩, g2, e2, h⟩ := bindC_some h
        simp only [flattenNeed] at hnd hreg
        obtain ⟨hrn, hnd0⟩ := List.nodup_cons.1 hnd
        obtain ⟨hndh, hndt, n3⟩ := List.nodup_append.1 hnd0
        have hrN : r < g.re := hreg r (List.mem_cons_self ..)
        have hregh : ∀ z ∈ flattenNeed h0, z < g.re := fun z hz =>
          hreg z (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
        have hregt : ∀ z ∈ flattenNeed t0, z < g.re := fun z hz =>
          hreg z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))
        obtain ⟨Kh, M1, P1, hh⟩ := mustAt_specL e1 hd hregh
        have hd1 : g1.drop = false := by rw [P1.drop]; exact hd
        have hle1 := P1.re_le
        have hregt1 : ∀ z ∈ flattenNeed t0, z < g1.re := fun z hz => Nat.lt_of_lt_of_le (hregt z hz) hle1
        obtain ⟨Kt, M2, P2, ht⟩ := mustAt_specL e2 hd1 hregt1
        have hle2 := P2.re_le
        obtain ⟨hh1, hh2, hh3, _⟩ := M1.facts
        obtain ⟨ht1, ht2, ht3, _⟩ := M2.facts
        have hne : hr ≠ tl := by
          intro e
          rcases hh1 with a | a <;> rcases ht1 with b | b
          · exact n3 hr a tl b e
          · have := hregh hr a; omega
          · have := hregt tl b; omega
          · omega
        have hhrt : hr ∉ flattenNeed t0 := fun e => by
          rcases hh1 with a | a
          · exact n3 hr a hr e rfl
          · have := hregt hr e; omega
        have htlh : tl ∉ flattenNeed h0 := fun e => by
          rcases ht1 with b | b
          · exact n3 tl e tl b rfl
          · have := hregh tl e; omega
        have hrh : r ∉ flattenNeed h0 := fun e => hrn (List.mem_append_left _ e)
        have hrt : r ∉ flattenNeed t0 := fun e => hrn (List.mem_append_right _ e)
        refine fin (decide (cap axe = 2)) nh0 nt0 [Pole.con hr tl r] (Kt ++ Kh) g2 rfl
          (show SplitL g.re (Need.both r h0 t0) nh0 nt0 (Pole.con hr tl r :: (Kt ++ Kh)) from
            SplitL.both r M1 (M2.mono hle1) hne)
          ((P1.trans P2).congr (fun y => by by_cases hy : y = o <;> simp [hy])) ?_ (fun z hz => ?_)
          (fun p hp x hx => ?_) (fun p hp z hz => ?_) (fun q hq z hz => ?_) h
        · refine List.nodup_append.2 ⟨M1.nodup hndh hregh, M2.nodup hndt hregt1, fun a ha b hb e => ?_⟩
          subst e
          rcases hh3 a ha with rfl | ha' <;> rcases ht3 a hb with hb' | hb'
          · exact hne hb'
          · exact hhrt hb'
          · exact htlh (hb' ▸ ha')
          · exact n3 a ha' a hb' rfl
        · rcases List.mem_append.1 hz with hz | hz
          · rcases hh3 z hz with rfl | h'
            · omega
            · have := hregh z h'; omega
          · rcases ht3 z hz with rfl | h'
            · omega
            · have := hregt z h'; omega
        · have hp0 : p ∈ Pole.con hr tl r :: (Kt ++ Kh) := hp
          rcases List.mem_cons.1 hp0 with rfl | hp
          · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> omega
          · rcases List.mem_append.1 hp with hp | hp
            · rcases ht2 p hp x hx with rfl | h'
              · omega
              · have := hregt x h'; omega
            · rcases hh2 p hp x hx with rfl | h'
              · omega
              · have := hregh x h'; omega
        · rw [List.mem_singleton] at hp
          rw [hp] at hz
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨M1.top hndh hregh, fun h' => hhrt (M2.inner _ h')⟩
          · exact ⟨fun h' => htlh (M1.inner _ h'), M2.top hndt hregt1⟩
          · exact ⟨fun h' => hrh (M1.inner _ h'), fun h' => hrt (M2.inner _ h')⟩
        · rcases List.mem_append.1 hq with hq | hq
          · rcases ht2 q hq z hz with rfl | h'
            · rcases ht1 with b | b
              · exact Or.inr (List.mem_append_right _ b)
              · exact Or.inl (by omega)
            · exact Or.inr (List.mem_append_right _ h')
          · rcases hh2 q hq z hz with rfl | h'
            · rcases hh1 with a | a
              · exact Or.inr (List.mem_append_left _ a)
              · exact Or.inl a
            · exact Or.inr (List.mem_append_left _ h')

/-- **`+into-need`** (Hoon line 6366) on any need: the axis is not 0, and `IntoL`. -/
theorem intoNeed_specL {axe : Nat} {ned nd nr : Need} {o : Nat} {g g' : Gen TM}
    (h : intoNeed axe ned o g = some ((nd, nr), g')) (hd : g.drop = false)
    (hnd : (flattenNeed ned).Nodup) (hreg : ∀ r ∈ flattenNeed ned, r < g.re) :
    1 ≤ axe ∧ ∃ sibs C Mu, IntoL g.re g'.re axe ned nd sibs C Mu ∧ nr = rollSibs sibs ∧
      Prep (fun x => if x = o then C ++ Mu else []) g g' := by
  unfold intoNeed at h
  by_cases h0 : axe = 0
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  refine ⟨by omega, ?_⟩
  by_cases h1 : axe = 1
  · rw [if_pos h1] at h
    have h' : some ((ned, Need.none), g) = some ((nd, nr), g') := h
    cases h'
    exact ⟨[], [], [], IntoL.stop _ _ _ (by omega), rfl,
      (Prep.refl g).congr (fun y => by split <;> rfl)⟩
  · rw [if_neg h1] at h
    obtain ⟨sibs, C, Mu, I, enr, hp⟩ := intoLoop_specL o axe ned [] [] g g' nd nr h hd hnd hreg
    refine ⟨sibs, C, Mu, I, ?_, hp.congr (fun y => by by_cases hy : y = o <;> simp [hy])⟩
    rw [enr, List.append_nil, rollTack_rev]

/-- `+into-sure` that gives: the looks taken apart, with the look at the axis for the edited noun, and the need
taken apart. -/
theorem intoSure_some {axe : Nat} {sur sd sr : Sure LS} {o : Nat} {g g' : Gen TM}
    (h : intoSure axe sur o g = some ((sd, sr), g')) :
    ∃ lr, intoLok axe sur.lok = some (sd.lok, lr) ∧ sr.lok = (if axe = 1 then lr else HoonSet.put lr axe) ∧
      intoNeed axe sur.ned o g = some ((sd.ned, sr.ned), g') := by
  unfold intoSure at h
  cases hk : intoLok axe sur.lok with
  | none => rw [hk] at h; cases h
  | some ll =>
    obtain ⟨ld, lr⟩ := ll
    rw [hk] at h
    simp only [Option.bind_some] at h
    cases hn : intoNeed axe sur.ned o g with
    | none => rw [hn] at h; cases h
    | some r =>
      obtain ⟨⟨nd, nr⟩, g1⟩ := r
      rw [hn] at h
      have h' : some (((⟨nd, ld⟩ : Sure LS), (⟨nr, if axe = 1 then lr else HoonSet.put lr axe⟩ : Sure LS)), g1) =
          some ((sd, sr), g') := h
      cases h'
      exact ⟨lr, rfl, rfl, rfl⟩

/-- **The looks of the edited noun are there exactly when those of the new part and of the noun that is edited
are**, with the look at the axis that `+into-sure` adds (Hoon line 6356). -/
theorem intoLok_all {axe : Nat} {lok ld lr : LS} (h : intoLok axe lok = some (ld, lr)) {x d r : Noun}
    (he : edit? axe d r = some x) :
    (HoonSet.toList lok).all (fun a => (slot? a x).isSome) =
      ((HoonSet.toList ld).all (fun a => (slot? a d).isSome) &&
        (HoonSet.toList (if axe = 1 then lr else HoonSet.put lr axe)).all (fun a => (slot? a r).isSome)) := by
  rw [recLok_all (IntoLook.slot_edit he).2, Bool.eq_iff_iff, Bool.and_eq_true, List.all_eq_true,
    List.all_eq_true, List.all_eq_true]
  exact IntoLook.intoLok_looks h he

/-! ## 5. The entry of the block -/

set_option maxHeartbeats 800000 in
/-- **The entry of a block whose need is taken apart by `+into-sure`.**  Before: the request of the need about
the noun `x` that is `r` with `d` at `axe`, in the form `intoForm fd fr`.  After: the requests of the need of the
new part about `d` and of the need of the edited noun about `r`, in the forms `fd` and `fr`, and the ops of
`+into-need` in front of the body.  The other requests `RS` of the block name other registers. -/
theorem into_entry {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {C Mu : List Pole}
    (I : IntoL N M axe ned nd sibs C Mu)
    (hnd : (flattenNeed ned).Nodup) (hlt : ∀ z ∈ flattenNeed ned, z < N) (hlax : laxIn false ned = true)
    {lok ld lr : LS} (hl : intoLok axe lok = some (ld, lr)) {x d r : Noun} (he : edit? axe d r = some x)
    (o : Nat) (fd fr : Form) (RS : List Req)
    (hap : ∀ q ∈ RS, ∀ z ∈ flattenNeed q.sur.ned, z < N ∧ z ∉ flattenNeed ned)
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (a a' : Regs) (hA : Agree N a a') :
    EntryRel O scry N (fun _ => True) (C ++ Mu) st tr
      (fills a (⟨o, ⟨ned, lok⟩, x, intoForm fd fr axe ned⟩ :: RS)) a'
      (⟨o, ⟨nd, ld⟩, d, fd⟩ :: ⟨o, ⟨rollSibs sibs, if axe = 1 then lr else HoonSet.put lr axe⟩, r, fr⟩ :: RS) := by
  have sem := fun b => I.sem O scry st tr fd fr hnd hlt hlax x d r he b
  obtain ⟨_, _, hreg3, _, _⟩ := I.facts hnd hlt
  have hlook := intoLok_all hl he
  generalize hF : intoForm fd fr axe ned = F at sem ⊢
  generalize (if axe = 1 then lr else HoonSet.put lr axe) = lr' at hlook ⊢
  have e1 : fills a (⟨o, ⟨ned, lok⟩, x, F⟩ :: RS) =
      (fills a RS).bind (fillReq · ⟨o, ⟨ned, lok⟩, x, F⟩) := by
    have := fills_swap [⟨o, ⟨ned, lok⟩, x, F⟩] RS a (fun q hq e he z hz hz' => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      subst hq
      exact (hap e he z hz').2 hz)
    rw [List.singleton_append] at this
    rw [this, fills_append]
    congr 1; funext b; exact fills_one b _
  have e2 : fills a' (⟨o, ⟨nd, ld⟩, d, fd⟩ :: ⟨o, ⟨(rollSibs sibs), lr'⟩, r, fr⟩ :: RS) =
      (fills a' RS).bind (fills · [⟨o, ⟨nd, ld⟩, d, fd⟩, ⟨o, ⟨(rollSibs sibs), lr'⟩, r, fr⟩]) := by
    rw [← fills_append]
    exact fills_swap [⟨o, ⟨nd, ld⟩, d, fd⟩, ⟨o, ⟨(rollSibs sibs), lr'⟩, r, fr⟩] RS a' (fun q hq e he z hz hz' => by
      have h1 := hap e he z hz'
      have h2 : z ∈ flattenNeed nd ++ flattenNeed (rollSibs sibs) := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact List.mem_append_left _ hz
        · exact List.mem_append_right _ hz
      rcases (hreg3 z h2).2 with h3 | h3
      · exact h1.2 h3
      · omega)
  -- the block's own requests, on two stores that agree below `N`
  have core : ∀ b b', Agree N b b' →
      (fillReq b ⟨o, ⟨ned, lok⟩, x, F⟩ = Option.none →
        fills b' [⟨o, ⟨nd, ld⟩, d, fd⟩, ⟨o, ⟨(rollSibs sibs), lr'⟩, r, fr⟩] = Option.none) ∧
      ∀ m2, fillReq b ⟨o, ⟨ned, lok⟩, x, F⟩ = some m2 →
        ∃ m2' m3', fills b' [⟨o, ⟨nd, ld⟩, d, fd⟩, ⟨o, ⟨(rollSibs sibs), lr'⟩, r, fr⟩] = some m2' ∧
          runOps O scry st m2' tr (C ++ Mu) = some (Tone.zero (A 0), m3', tr, st) ∧ Agree N m2 m3' := by
    intro b b' hAb
    have hq : fillReq b ⟨o, ⟨ned, lok⟩, x, F⟩ =
        if ((HoonSet.toList ld).all (fun a => (slot? a d).isSome) &&
          (HoonSet.toList lr').all (fun a => (slot? a r).isSome)) then fillNeed F ned (x) b
        else Option.none := by
      show (if (HoonSet.toList lok).all (fun a => (slot? a (x)).isSome) then _ else _) = _
      rw [hlook]
    have hc : fills b' [⟨o, ⟨nd, ld⟩, d, fd⟩, ⟨o, ⟨(rollSibs sibs), lr'⟩, r, fr⟩] =
        (if (HoonSet.toList ld).all (fun a => (slot? a d).isSome) then fillNeed fd nd d b' else Option.none).bind
          (fun z => if (HoonSet.toList lr').all (fun a => (slot? a r).isSome) then fillNeed fr (rollSibs sibs) r z
            else Option.none) := by
      rw [fills_cons]
      show (fillReq b' ⟨o, ⟨nd, ld⟩, d, fd⟩).bind (fun z => fills z [⟨o, ⟨(rollSibs sibs), lr'⟩, r, fr⟩]) =
        (fillReq b' ⟨o, ⟨nd, ld⟩, d, fd⟩).bind (fun z => fillReq z ⟨o, ⟨(rollSibs sibs), lr'⟩, r, fr⟩)
      congr 1; funext z; exact fills_one z _
    rw [hq, hc]
    cases c1 : (HoonSet.toList ld).all (fun a => (slot? a d).isSome) with
    | false => exact ⟨fun _ => rfl, fun m2 e => by simp at e⟩
    | true =>
      cases c2 : (HoonSet.toList lr').all (fun a => (slot? a r).isSome) with
      | false =>
        refine ⟨fun _ => ?_, fun m2 e => by simp at e⟩
        show (fillNeed fd nd d b').bind (fun _ => Option.none) = Option.none
        cases fillNeed fd nd d b' <;> rfl
      | true =>
        show (fillNeed F ned (x) b = Option.none →
            (fillNeed fd nd d b').bind (fillNeed fr (rollSibs sibs) r) = Option.none) ∧
          ∀ m2, fillNeed F ned (x) b = some m2 →
            ∃ m2' m3', (fillNeed fd nd d b').bind (fillNeed fr (rollSibs sibs) r) = some m2' ∧
              runOps O scry st m2' tr (C ++ Mu) = some (Tone.zero (A 0), m3', tr, st) ∧ Agree N m2 m3'
        obtain ⟨s1, s2⟩ := sem b'
        have hfr := FRel.fillNeed F ned (x) hAb
        refine ⟨fun e => ?_, fun m2 e => ?_⟩
        · rw [e] at hfr
          exact s1 (FRel.none_left hfr)
        · rw [e] at hfr
          obtain ⟨mb, emb, hAm⟩ := FRel.some_left hfr
          obtain ⟨m2', m3', f1, f2, f3⟩ := s2 mb emb
          exact ⟨m2', m3', f1, f2, hAm.trans f3⟩
  have hR := FRel.fills RS hA
  refine entryRel_intro O scry (C ++ Mu) st tr _ _ _ (fun e => ?_) (fun m2 e => ?_)
  · rw [e1] at e
    rw [e2]
    cases eb : fills a RS with
    | none =>
      rw [eb] at hR
      rw [FRel.none_left hR]
      rfl
    | some b =>
      rw [eb] at hR e
      obtain ⟨b', eb', hAb⟩ := FRel.some_left hR
      rw [eb']
      exact (core b b' hAb).1 e
  · rw [e1] at e
    rw [e2]
    cases eb : fills a RS with
    | none => rw [eb] at e; cases e
    | some b =>
      rw [eb] at hR e
      obtain ⟨b', eb', hAb⟩ := FRel.some_left hR
      rw [eb']
      exact (core b b' hAb).2 m2 e


/-! ## 6. One `+into-sure` as an equation of runs -/

theorem intoSure_ax {axe : Nat} {sur sd sr : Sure LS} {o : Nat} {g g' : Gen TM}
    (h : intoSure axe sur o g = some ((sd, sr), g')) : 1 ≤ axe := by
  obtain ⟨_, _, _, hn⟩ := intoSure_some h
  unfold intoNeed at hn
  by_cases h0 : axe = 0
  · rw [if_pos h0] at hn; cases hn
  · omega

set_option maxHeartbeats 1600000 in
/-- **One `+into-sure`** (Hoon line 6345) of the sure need `sur` at the block `o`, which is no soft label.  The
state after is well formed, with the ops in front of the block; the two needs name registers of the need or new
ones, none twice.  For the noun `x` that is `r` with `d` at `axe`: the run of the state after, with the requests
of the need of the new part about `d` and of the need of the edited noun about `r`, is the run of the state
before with the request of the need about `x`, in the form `intoForm fd fr`; the other requests (`L1`, `L2` and
those of the other frames) name other registers. -/
theorem into_step {s : GenSf TM} {gb : Gen TM} {o axe : Nat} {sur sd sr : Sure LS} (hok : StOK s)
    (hs : intoSure axe sur o s.g = some ((sd, sr), gb)) (hlax : laxIn false sur.ned = true)
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < s.g.re)
    (hnc : ∀ x ∈ flattenNeed sur.ned, HoonMap.get s.g.cond x = none)
    (hto : HoonMap.get s.sofp o = none) (hts : HoonMap.get s.soft o = none)
    (hpo : ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ o ∧ c.last ≠ o) :
    ∃ K, Prep (at1 o K) s.g gb ∧ StOK ⟨gb, s.soft, s.sofp⟩ ∧
    (flattenNeed sd.ned ++ flattenNeed sr.ned).Nodup ∧
    (∀ z ∈ flattenNeed sd.ned ++ flattenNeed sr.ned, z < gb.re ∧ (z ∈ flattenNeed sur.ned ∨ s.g.re ≤ z)) ∧
    (∀ x, HoonMap.get (unpM gb) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, at1 o K x ++ b.body, b.fin⟩) ∧
    ∀ {σ : Type} (w : World σ) (o0 : Nat) (x d r : Noun) (fd fr : Form) (L1 L2 : List Req),
      edit? axe d r = some x →
      HoonMap.get s.soft o0 = none →
      (∃ b, HoonMap.get (unpM s.g) o0 = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ flattenNeed sur.ned) →
      RunS (gul := gul) w ⟨gb, s.soft, s.sofp⟩ (jmp0 o0) (L1 ++ ⟨o, sd, d, fd⟩ :: ⟨o, sr, r, fr⟩ :: L2) =
        RunS (gul := gul) w s (jmp0 o0) (L1 ++ ⟨o, sur, x, intoForm fd fr axe sur.ned⟩ :: L2) := by
  obtain ⟨lr, hl, hlr, hn⟩ := intoSure_some hs
  obtain ⟨_, sibs, C, Mu, I, enr, P0⟩ := intoNeed_specL hn hok.nodrop hnd hlt
  obtain ⟨_, hndn0, hregn0, hKf, _⟩ := I.facts hnd hlt
  have esr : sr = ⟨rollSibs sibs, if axe = 1 then lr else HoonSet.put lr axe⟩ := by
    obtain ⟨n, l⟩ := sr
    have e1 : n = rollSibs sibs := enr
    have e2 : l = if axe = 1 then lr else HoonSet.put lr axe := hlr
    rw [e1, e2]
  have hndn : (flattenNeed sd.ned ++ flattenNeed sr.ned).Nodup := by rw [enr]; exact hndn0
  have hregn : ∀ z ∈ flattenNeed sd.ned ++ flattenNeed sr.ned,
      z < gb.re ∧ (z ∈ flattenNeed sur.ned ∨ s.g.re ≤ z) := by rw [enr]; exact hregn0
  have P : Prep (at1 o (C ++ Mu)) s.g gb := P0
  have hcK : ∀ x, ∀ p ∈ at1 o (C ++ Mu) x, ∀ y ∈ Opt.poleRegs p, p ∈ C ++ Mu := fun x p hp y _ => by
    unfold at1 at hp
    by_cases hx : x = o
    · rw [if_pos hx] at hp; exact hp
    · rw [if_neg hx] at hp; cases hp
  have hunp := unpM_prep P (fun x p hp y hy => by
    rcases ((hKf p (hcK x p hp y hy)).2 y hy).2 with h | h
    · exact hnc y h
    · exact cond_none_of_ge hok h)
  have hok' : StOK ⟨gb, s.soft, s.sofp⟩ :=
    StOK_prep hok P (fun x p hp y hy => ((hKf p (hcK x p hp y hy)).2 y hy).1) (NoPl.at1 hts hpo)
  refine ⟨C ++ Mu, P, hok', hndn, hregn, hunp, ?_⟩
  intro σ w o0 x d r fd fr L1 L2 hedit hso hb hctx
  generalize hF : intoForm fd fr axe sur.ned = F
  have hA : ∀ q ∈ L1, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ flattenNeed sur.ned :=
    fun q hq z hz => hctx q (by simp [hq]) z hz
  have e1 : ReqEq (L1 ++ (⟨o, sd, d, fd⟩ : Req) :: ⟨o, sr, r, fr⟩ :: L2)
      ((⟨o, sd, d, fd⟩ : Req) :: ⟨o, sr, r, fr⟩ :: (L1 ++ L2)) :=
    ReqEq.swap3 (A := L1) (B := [⟨o, sd, d, fd⟩, ⟨o, sr, r, fr⟩]) L2 (fun q hq e he z hz hz' => by
      obtain ⟨h1, h2⟩ := hA q hq z hz
      have h3 : z ∈ flattenNeed sd.ned ++ flattenNeed sr.ned := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        · exact List.mem_append_left _ hz'
        · exact List.mem_append_right _ hz'
      rcases (hregn z h3).2 with h4 | h4
      · exact h2 h4
      · omega)
  have e2 : ReqEq (L1 ++ (⟨o, sur, x, F⟩ : Req) :: L2)
      ((⟨o, sur, x, F⟩ : Req) :: (L1 ++ L2)) :=
    ReqEq.swap3 (A := L1) (B := [⟨o, sur, x, F⟩]) L2 (fun q hq e he z hz hz' => by
      simp only [List.mem_singleton] at he
      subst he
      exact (hA q hq z hz).2 hz')
  rw [RunS_reqEq (s := ⟨gb, s.soft, s.sofp⟩) w _ e1
      (by show labs s _ = labs s _; simp [labs, List.filter_cons, hto]),
    RunS_reqEq w _ e2 (by simp [labs, List.filter_cons, hto])]
  have claim : ∀ x0 (st0 : σ) (tr : Trace) (a a' : Regs), Agree s.g.re a a' →
      EntryRel w.O gul s.g.re (fun _ => True) (at1 o (C ++ Mu) x0) st0 tr
        (fills a ((((⟨o, sur, x, F⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0))) a'
        ((((⟨o, sd, d, fd⟩ : Req) :: ⟨o, sr, r, fr⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0)) := by
    intro x0 st0 tr a a' hAg
    by_cases hx : x0 = o
    · subst hx
      rw [show at1 x0 (C ++ Mu) x0 = (C ++ Mu) from if_pos rfl]
      have f1 : (((⟨x0, sur, x, F⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0) =
          ⟨x0, sur, x, F⟩ :: ((L1 ++ L2) ++ w.frames).filter (·.o == x0) :=
        filter_cons_eq (⟨x0, sur, x, F⟩ : Req) _
      have f2 : (((⟨x0, sd, d, fd⟩ : Req) :: ⟨x0, sr, r, fr⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0) =
          ⟨x0, sd, d, fd⟩ :: ⟨x0, sr, r, fr⟩ :: ((L1 ++ L2) ++ w.frames).filter (·.o == x0) :=
        (filter_cons_eq (⟨x0, sd, d, fd⟩ : Req) _).trans (congrArg _ (filter_cons_eq (⟨x0, sr, r, fr⟩ : Req) _))
      rw [f1, f2]
      subst hF
      rw [esr]
      exact into_entry I hnd hlt hlax hl hedit x0 fd fr _
        (fun q hq z hz => hctx q (List.mem_filter.1 hq).1 z hz) w.O gul st0 tr a a' hAg
    · rw [show at1 o (C ++ Mu) x0 = [] from if_neg hx]
      have f1 : (((⟨o, sur, x, F⟩ : Req) :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0) =
          ((L1 ++ L2) ++ w.frames).filter (·.o == x0) :=
        filter_cons_ne (q := (⟨o, sur, x, F⟩ : Req)) (Ne.symm hx)
      have f2 : (((⟨o, sd, d, fd⟩ : Req) :: ⟨o, sr, r, fr⟩ :: (L1 ++ L2)) ++ w.frames).filter (·.o == x0) =
          ((L1 ++ L2) ++ w.frames).filter (·.o == x0) :=
        (filter_cons_ne (q := (⟨o, sd, d, fd⟩ : Req)) (Ne.symm hx)).trans
          (filter_cons_ne (q := (⟨o, sr, r, fr⟩ : Req)) (Ne.symm hx))
      rw [f1, f2]
      exact entryRel_same w.O gul st0 tr rfl hAg
  have hcd : gb.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
  exact RunS_prep (gul := gul) (s := s) (s' := ⟨gb, s.soft, s.sofp⟩) hok (Stable.true _) (at1 o (C ++ Mu)) hunp rfl rfl
    (fun k _ => by show HoonMap.get gb.cond k = _; rw [hcd])
    (fun x0 e he => if_neg (fun h => by rw [h, hts] at he; cases he)) o0 hb hso w _ _
    (labsU_of_labs (by show labs s _ = labs s _; simp [labs, List.filter_cons, hto]))
    (fun q hq z hz => by
      have hq' := (List.mem_filter.1 hq).1
      simp only [List.cons_append, List.mem_cons] at hq'
      rcases hq' with rfl | hq'
      · exact hlt z hz
      · exact (hctx q hq' z hz).1)
    (fun x0 _ st0 tr a a' hAg _ => claim x0 st0 tr a a' hAg)
    (claim o0 w.st w.trace w.store w.store (Agree.refl _ _))


/-! ## 7. A list of `+into-sure`s -/

/-- The request of the need that is taken apart, in the form that `+into-sure` leaves. -/
def Spt.oldI (axe : Nat) (x : Noun) (fd fr : Form) (t : Spt) : Req :=
  ⟨t.o, t.sur, x, intoForm fd fr axe t.sur.ned⟩

/-- The states of the steps `T`, one after another: `+into-sure` at each block.  In a step `t`, `t.sh` is the
need of the new part and `t.st` the need of the edited noun. -/
inductive Inl (axe : Nat) : Gen TM → Gen TM → List Spt → Prop
  | nil (g : Gen TM) : Inl axe g g []
  | cons {g gb g' : Gen TM} {t : Spt} {T : List Spt} (step : intoSure axe t.sur t.o g = some ((t.sh, t.st), gb))
      (rest : Inl axe gb g' T) : Inl axe g g' (t :: T)

set_option maxHeartbeats 1600000 in
/-- **The law of a list of `+into-sure`s.**  The state after is well formed, with ops in front of the blocks of
the steps only.  The new needs name registers of the needs they come from or new ones, none twice.  For the noun
`x` that is `r` with `d` at `axe`: the run of the state after under the requests of the needs of the new part
about `d` and of the edited noun about `r` is the run of the state before under the requests of the needs about
`x`; the other requests (`L1`, `L2` and those of the other frames) name other registers. -/
theorem inl_law (axe : Nat) : ∀ (T : List Spt) {s : GenSf TM} {g' : Gen TM}, Inl axe s.g g' T → StOK s →
    (∀ t ∈ T, laxIn false t.sur.ned = true) →
    (T.flatMap Spt.regs).Nodup → (∀ x ∈ T.flatMap Spt.regs, x < s.g.re) →
    (∀ x ∈ T.flatMap Spt.regs, HoonMap.get s.g.cond x = none) →
    (∀ t ∈ T, HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none) →
    (∀ t ∈ T, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ t.o ∧ c.last ≠ t.o) →
    ∃ KK : Nat → List Pole, StOK ⟨g', s.soft, s.sofp⟩ ∧ Prep KK s.g g' ∧
    (∀ x, HoonMap.get (unpM g') x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, KK x ++ b.body, b.fin⟩) ∧
    (∀ x, (∀ t ∈ T, t.o ≠ x) → KK x = []) ∧
    (T.flatMap Spt.nregs).Nodup ∧
    (∀ t ∈ T, ∀ x ∈ t.nregs, x < g'.re ∧ (s.g.re ≤ x ∨ x ∈ t.regs)) ∧
    ∀ {σ : Type} (w : World σ) (o : Nat) (x d r : Noun) (fd fr : Form) (L1 L2 : List Req),
      edit? axe d r = some x →
      HoonMap.get s.soft o = none →
      (∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) →
      (∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ T.flatMap Spt.regs) →
      RunS (gul := gul) w ⟨g', s.soft, s.sofp⟩ (jmp0 o) (L1 ++ (T.flatMap (Spt.news d r fd fr) ++ L2)) =
        RunS (gul := gul) w s (jmp0 o) (L1 ++ (T.map (Spt.oldI axe x fd fr) ++ L2))
  | [], s, g', M, hok, _, _, _, _, _, _ => by
    cases M
    refine ⟨fun _ => [], hok, Prep.refl s.g, fun x => ?_, fun _ _ => rfl, List.nodup_nil,
      (fun t ht => by cases ht), fun w o x d r fd fr L1 L2 _ _ _ _ => rfl⟩
    cases HoonMap.get (unpM s.g) x <;> rfl
  | t :: T, s, g', M, hok, hlax, hnd, hlt, hnc, hT, hPl => by
    cases M with
    | @cons _ gb _ _ _ step rest =>
    have hnd' : (t.regs ++ T.flatMap Spt.regs).Nodup := hnd
    obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.1 hnd'
    have hlt1 : ∀ x ∈ t.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hlt2 : ∀ x ∈ T.flatMap Spt.regs, x < s.g.re := fun x hx =>
      hlt x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    obtain ⟨K, P, hok1, hndn, hreg1, hunp1, hrun1⟩ := into_step (gul := gul) hok step (hlax t (by simp)) nd1 hlt1
      (fun x hx => hnc x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx))
      (hT t (by simp)).1 (hT t (by simp)).2 (hPl t (by simp))
    have hre1 := P.re_le
    have hcd : gb.cond = s.g.cond := by
      have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
    obtain ⟨KK, hok', P', hunp', hKK, nN, rN, hrun⟩ := inl_law axe T (s := ⟨gb, s.soft, s.sofp⟩) rest hok1
      (fun t' ht' => hlax t' (List.mem_cons_of_mem _ ht')) nd2
      (fun x hx => by have := hlt2 x hx; show x < gb.re; omega)
      (fun x hx => by
        show HoonMap.get gb.cond x = none
        rw [hcd]; exact hnc x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx))
      (fun t' ht' => hT t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => hPl t' (List.mem_cons_of_mem _ ht'))
    have hre3 : gb.re ≤ g'.re := P'.re_le
    have hreg1 : ∀ x ∈ t.nregs, x < gb.re ∧ (x ∈ t.regs ∨ s.g.re ≤ x) := hreg1
    refine ⟨fun x => KK x ++ at1 t.o K x, hok', P.trans P', fun x => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
    · rw [hunp' x, hunp1 x]
      cases HoonMap.get (unpM s.g) x with
      | none => rfl
      | some b =>
        show some (⟨b.par, KK x ++ (at1 t.o K x ++ b.body), b.fin⟩ : Blob) =
          some ⟨b.par, (KK x ++ at1 t.o K x) ++ b.body, b.fin⟩
        rw [List.append_assoc]
    · show KK x ++ at1 t.o K x = []
      rw [hKK x (fun t' ht' => hx t' (List.mem_cons_of_mem _ ht')),
        show at1 t.o K x = [] from if_neg (fun e => hx t (by simp) e.symm)]
      rfl
    · show (t.nregs ++ T.flatMap Spt.nregs).Nodup
      refine List.nodup_append.2 ⟨hndn, nN, fun x hx y hy e => ?_⟩
      subst e
      obtain ⟨t', ht', hy'⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, h2⟩ := rN t' ht' x hy'
      obtain ⟨h0, h1⟩ := hreg1 x hx
      rcases h2 with h2 | h2
      · have : gb.re ≤ x := h2
        omega
      · have hxT : x ∈ T.flatMap Spt.regs := List.mem_flatMap.2 ⟨t', ht', h2⟩
        rcases h1 with h1 | h1
        · exact nd3 x h1 x hxT rfl
        · have := hlt2 x hxT; omega
    · intro t' ht' x hx
      rcases List.mem_cons.1 ht' with rfl | ht'
      · obtain ⟨h0, h1⟩ := hreg1 x hx
        exact ⟨by omega, h1.symm⟩
      · obtain ⟨h1, h2⟩ := rN t' ht' x hx
        refine ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · have : gb.re ≤ x := h2
          exact Or.inl (by omega)
        · exact Or.inr h2
    · intro σ w o x d r fd fr L1 L2 hedit hsf hb hctx
      obtain ⟨b, hb1, hb2⟩ := hb
      have hctx1 : ∀ q ∈ L1 ++ L2 ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned, z < s.g.re ∧ z ∉ t.regs ∧
          z ∉ T.flatMap Spt.regs := fun q hq z hz => by
        obtain ⟨h1, h2⟩ := hctx q hq z hz
        rw [List.flatMap_cons] at h2
        exact ⟨h1, fun h => h2 (List.mem_append_left _ h), fun h => h2 (List.mem_append_right _ h)⟩
      have r2 := hrun w o x d r fd fr (L1 ++ t.news d r fd fr) L2 hedit hsf
        ⟨⟨b.par, at1 t.o K o ++ b.body, b.fin⟩, by rw [hunp1 o, hb1]; rfl, hb2⟩
        (fun q hq z hz => by
          show z < gb.re ∧ _
          simp only [List.mem_append] at hq
          rcases hq with ((hq | hq) | hq) | hq
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩
          · have hz' : z ∈ t.nregs := by
              simp only [Spt.news, List.mem_cons, List.mem_nil_iff, or_false] at hq
              rcases hq with rfl | rfl
              · exact List.mem_append_left _ hz
              · exact List.mem_append_right _ hz
            obtain ⟨h0, h1⟩ := hreg1 z hz'
            refine ⟨h0, fun h2 => ?_⟩
            rcases h1 with h1 | h1
            · exact nd3 z h1 z h2 rfl
            · have := hlt2 z h2; omega
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩
          · obtain ⟨h1, _, h3⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨by omega, h3⟩)
      have r1 := hrun1 w o x d r fd fr L1 (T.map (Spt.oldI axe x fd fr) ++ L2) hedit hsf ⟨b, hb1, hb2⟩
        (fun q hq z hz => by
          simp only [List.mem_append] at hq
          rcases hq with (hq | hq | hq) | hq
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨h1, h2⟩
          · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hq
            have hzT : z ∈ T.flatMap Spt.regs := List.mem_flatMap.2 ⟨t', ht', hz⟩
            exact ⟨hlt2 z hzT, fun h => nd3 z h z hzT rfl⟩
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨h1, h2⟩
          · obtain ⟨h1, h2, _⟩ := hctx1 q (by simp [hq]) z hz
            exact ⟨h1, h2⟩)
      have e1 : L1 ++ (List.flatMap (Spt.news d r fd fr) (t :: T) ++ L2) =
          (L1 ++ t.news d r fd fr) ++ (T.flatMap (Spt.news d r fd fr) ++ L2) := by simp
      have e2 : (L1 ++ t.news d r fd fr) ++ (T.map (Spt.oldI axe x fd fr) ++ L2) =
          L1 ++ ⟨t.o, t.sh, d, fd⟩ :: ⟨t.o, t.st, r, fr⟩ :: (T.map (Spt.oldI axe x fd fr) ++ L2) := by
        simp [Spt.news]
      have e3 : L1 ++ (List.map (Spt.oldI axe x fd fr) (t :: T) ++ L2) =
          L1 ++ ⟨t.o, t.sur, x, intoForm fd fr axe t.sur.ned⟩ :: (T.map (Spt.oldI axe x fd fr) ++ L2) := by
        simp [Spt.oldI]
      rw [e1, r2, e2, r1, e3]


/-! ## 8. `+into` of a need with no soft entry, as a list of `+into-sure`s -/

/-- The gate of `+into` at an entry that is no soft label is `+into-sure` at its block. -/
theorem intoEntS_plain {axe : Nat} {e : LazyEnt LS} {s s' : GenSf TM} {b c : List (LazyEnt LS)}
    (h : intoEntS axe e s = some ((b, c), s')) (hn : HoonMap.get s.sofp e.o = none) :
    ∃ sh st g1, intoSure axe e.sure e.o s.g = some ((sh, st), g1) ∧ s' = ⟨g1, s.soft, s.sofp⟩ ∧
      b = entIf e.o e.way sh ∧ c = entIf e.o e.way st := by
  unfold intoEntS at h
  obtain ⟨sof, s1, h1, h⟩ := bind_some h
  have h1' : some (HoonMap.get s.sofp e.o, s) = some (sof, s1) := h1
  rw [hn] at h1'
  cases h1'
  have h' : liftS (intoEnt axe e) s = some ((b, c), s') := h
  obtain ⟨g1, hg, rfl⟩ := liftS_some h'
  unfold intoEnt at hg
  obtain ⟨⟨sh, st⟩, g2, e1, hg⟩ := bindC_some hg
  have hg2 : some ((entIf e.o e.way sh, entIf e.o e.way st), g2) = some ((b, c), g1) := hg
  cases hg2
  exact ⟨sh, st, _, e1, rfl, rfl, rfl⟩

/-- **The walk of `+into` over entries that are no soft labels** is a list of `+into-sure`s, one per entry at
its block; the needs handed back are those that ask for something, in the order of the entries. -/
theorem spinInto_inl (axe : Nat) : ∀ (es : List (LazyEnt LS)) {s s' : GenSf TM} {hs ts : List (List (LazyEnt LS))},
    spinSplit (intoEntS axe) es s = some ((hs, ts), s') → (∀ e ∈ es, HoonMap.get s.sofp e.o = none) →
    s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ ∃ T, Inl axe s.g s'.g T ∧
      T.map (fun t => (t.o, t.sur)) = entKeys es ∧
      entKeys hs.flatten = (T.filter fun t => !sureEmpty t.sh).map (fun t => (t.o, t.sh)) ∧
      entKeys ts.flatten = (T.filter fun t => !sureEmpty t.st).map (fun t => (t.o, t.st))
  | [], s, s', hs, ts, h, _ => by
    have h' : some ((([] : List (List (LazyEnt LS))), ([] : List (List (LazyEnt LS)))), s) = some ((hs, ts), s') := h
    cases h'
    exact ⟨rfl, rfl, [], Inl.nil _, rfl, rfl, rfl⟩
  | e :: es, s, s', hs, ts, h, hn => by
    have h0 : (intoEntS axe e >>= fun bc => spinSplit (intoEntS axe) es >>= fun r =>
        (pure (bc.1 :: r.1, bc.2 :: r.2) : CMS TM _)) s = some ((hs, ts), s') := h
    obtain ⟨⟨b, c⟩, s1, h1, h⟩ := bind_some h0
    obtain ⟨⟨bs, cs⟩, s2, h2, h⟩ := bind_some h
    have h' : some ((b :: bs, c :: cs), s2) = some ((hs, ts), s') := h
    cases h'
    obtain ⟨sh, st, g1, hsp, rfl, rfl, rfl⟩ := intoEntS_plain h1 (hn e (by simp))
    obtain ⟨i1, i2, T, M, k1, k2, k3⟩ := spinInto_inl axe es h2 (fun e' he' => hn e' (List.mem_cons_of_mem _ he'))
    refine ⟨i1, i2, ⟨e.o, e.sure, sh, st⟩ :: T, Inl.cons hsp M, ?_, ?_, ?_⟩
    · show (e.o, e.sure) :: T.map (fun t => (t.o, t.sur)) = (e.o, e.sure) :: entKeys es
      rw [k1]
    · show entKeys (entIf e.o e.way sh ++ bs.flatten) = _
      rw [entKeys_entIf, k2, List.filter_cons]
      cases sureEmpty sh <;> rfl
    · show entKeys (entIf e.o e.way st ++ cs.flatten) = _
      rw [entKeys_entIf, k3, List.filter_cons]
      cases sureEmpty st <;> rfl

/-- **`+into`** (Hoon line 6410) of a need with no entry at a soft label: a new block that hops to the `then`
of the `next`, `+into-sure` of the sure need at it, and of each entry at its block. -/
theorem intoLS_inl {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {don rcp : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((don, rcp, o), s')) (hok : StOK s) (hN : NoSoftEnt s nex.laz) :
    o = s.g.bo ∧ s'.soft = s.soft ∧ s'.sofp = s.sofp ∧
    ∃ T, Inl axe (hopS s nex.th).g s'.g (⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T) ∧
      T.map (fun t => (t.o, t.sur)) = entKeys nex.laz.ents ∧
      entKeys don.ents = (T.filter fun t => !sureEmpty t.sh).map (fun t => (t.o, t.sh)) ∧
      entKeys rcp.ents = (T.filter fun t => !sureEmpty t.st).map (fun t => (t.o, t.st)) := by
  unfold intoLS at h
  obtain ⟨o1, s1, he, h⟩ := bind_some h
  rw [emit_eq s _ hok.nodrop] at he
  cases he
  obtain ⟨⟨hd, tl⟩, s2, hl, h⟩ := bind_some h
  have h' : some ((hd, tl, s.g.bo), s2) = some ((don, rcp, o), s') := h
  cases h'
  unfold intoLoopLS at hl
  obtain ⟨⟨sh, st⟩, s3, h1, hl⟩ := bind_some hl
  obtain ⟨g1, hg, rfl⟩ := liftS_some h1
  have hl : (if nex.laz.ents.isEmpty = true then
        (pure ((⟨sh, []⟩ : Lazy LS), (⟨st, []⟩ : Lazy LS)) : CMS TM (Lazy LS × Lazy LS))
      else (spinSplit (intoEntS axe) nex.laz.ents >>= fun r =>
        (pure ((⟨sh, r.1.flatten⟩ : Lazy LS), (⟨st, r.2.flatten⟩ : Lazy LS)) : CMS TM _)))
      (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = some ((don, rcp), s') := hl
  by_cases hE : nex.laz.ents.isEmpty = true
  · rw [if_pos hE] at hl
    have hl' : some (((⟨sh, []⟩ : Lazy LS), (⟨st, []⟩ : Lazy LS)),
        (⟨g1, s.soft, s.sofp⟩ : GenSf TM)) = some ((don, rcp), s') := hl
    cases hl'
    have he0 : nex.laz.ents = [] := List.isEmpty_iff.1 hE
    exact ⟨rfl, rfl, rfl, [], Inl.cons hg (Inl.nil _), by rw [he0]; rfl, rfl, rfl⟩
  · rw [if_neg hE] at hl
    have hl2 : (spinSplit (intoEntS axe) nex.laz.ents >>= fun r =>
        (pure ((⟨sh, r.1.flatten⟩ : Lazy LS), (⟨st, r.2.flatten⟩ : Lazy LS)) : CMS TM _))
        (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = some ((don, rcp), s') := hl
    obtain ⟨⟨hs, ts⟩, s4, h2, hl⟩ := bind_some hl2
    have hl' : some (((⟨sh, hs.flatten⟩ : Lazy LS), (⟨st, ts.flatten⟩ : Lazy LS)), s4) = some ((don, rcp), s') := hl
    cases hl'
    obtain ⟨i1, i2, T, M, k1, k2, k3⟩ := spinInto_inl axe nex.laz.ents h2 hN
    exact ⟨rfl, i1, i2, T, Inl.cons hg M, k1, k2, k3⟩


/-! ## 9. (INTO): the law of `+into` for a need with no soft entry -/

/-- One form for all the needs of a list of `+into-sure`s: at each register, the form of the step that names
it. -/
def intoFormL (axe : Nat) (fd fr : Form) : List Spt → Form
  | [] => fd
  | t :: T => pickF t.regs (intoForm fd fr axe t.sur.ned) (intoFormL axe fd fr T)

theorem intoFormL_in (axe : Nat) (fd fr : Form) : ∀ (T : List Spt), (T.flatMap Spt.regs).Nodup → ∀ t ∈ T, ∀ z ∈ t.regs,
    (intoForm fd fr axe t.sur.ned).isWhole z = (intoFormL axe fd fr T).isWhole z ∧
    (intoForm fd fr axe t.sur.ned).rest z = (intoFormL axe fd fr T).rest z
  | [], _, t, ht, _, _ => by cases ht
  | t0 :: T, hnd, t, ht, z, hz => by
    have hnd' : (t0.regs ++ T.flatMap Spt.regs).Nodup := hnd
    obtain ⟨_, nd2, nd3⟩ := List.nodup_append.1 hnd'
    show _ = (pickF t0.regs (intoForm fd fr axe t0.sur.ned) (intoFormL axe fd fr T)).isWhole z ∧
      _ = (pickF t0.regs (intoForm fd fr axe t0.sur.ned) (intoFormL axe fd fr T)).rest z
    rcases List.mem_cons.1 ht with e | ht
    · rw [e] at hz ⊢
      obtain ⟨a, b⟩ := pickF_in t0.regs (intoForm fd fr axe t0.sur.ned) (intoFormL axe fd fr T) hz
      exact ⟨a.symm, b.symm⟩
    · obtain ⟨a, b⟩ := pickF_out t0.regs (intoForm fd fr axe t0.sur.ned) (intoFormL axe fd fr T)
        (fun h => nd3 z h z (List.mem_flatMap.2 ⟨t, ht, hz⟩) rfl)
      obtain ⟨c, d⟩ := intoFormL_in axe fd fr T nd2 t ht z hz
      exact ⟨c.trans a.symm, d.trans b.symm⟩

theorem fills_none_has : ∀ (L : List Req) (m : Regs) (q : Req), q ∈ L → (∀ m', fillReq m' q = Option.none) →
    fills m L = Option.none
  | [], _, _, h, _ => by cases h
  | a :: L, m, q, h, hq => by
    rw [fills_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [hq]; rfl
    · cases fillReq m a with
      | none => rfl
      | some m1 => exact fills_none_has L m1 q h hq

/-- What `+into` hands back, from the state `s` to `s'` with the need `don` of the new part and the need `rcp` of
the edited noun at the new block `o`. -/
structure IntoPost (axe : Nat) (s s' : GenSf TM) (nex : NextL LS) (don rcp : Lazy LS) (o : Nat) (gul : Noun := A 0) : Prop where
  ok : StOK s'
  soft : s'.soft = s.soft
  sofp : s'.sofp = s.sofp
  o_eq : o = s.g.bo
  bo_eq : s'.g.bo = s.g.bo + 1
  re_le : s.g.re ≤ s'.g.re
  cond_eq : s'.g.cond = s.g.cond
  tags : s'.g.tags = s.g.tags
  /-- frame: an old block that holds no entry of the need has the same open code -/
  frame : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) nex.laz whole, q.o ≠ x) →
    HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  /-- every old block stays, with its parameters -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∃ b', HoonMap.get (unpM s'.g) x = some b' ∧ b'.par = b.par
  /-- `o` is a new block without parameters -/
  o_blk : ∃ b, HoonMap.get (unpM s'.g) o = some b ∧ b.par = []
  /-- the entries of the two needs are at blocks of entries of the need -/
  ent : ∀ q ∈ entries (A 0) don whole ++ entries (A 0) rcp whole, ∃ e ∈ entries (A 0) nex.laz whole, e.o = q.o
  /-- their registers are new or those of the need, none twice -/
  regs : ∀ x ∈ lazyRegs don ++ lazyRegs rcp, x < s'.g.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs nex.laz)
  nodup : (lazyRegs don ++ lazyRegs rcp).Nodup
  /-- (RUN), first line: for the noun `x` that is `r` with `d` at `axe`, the new code from the new block under
  the need of the new part about `d` and the need of the edited noun about `r`, against the old code from the
  target of the `next` under the need about `x`, in one form -/
  run : ∀ {σ : Type} (w : World σ) (x d r : Noun) (fd fr : Form) (rs : List Rider),
    edit? axe d r = some x →
    WOld w s (nex.laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) →
    RidersApart ((nex.laz, A 0, whole) :: rs) →
    ∃ f', RunS (gul := gul) w s' (jmp0 o) (riders o ((don, d, fd) :: (rcp, r, fr) :: rs)) =
      RunS (gul := gul) w s nex.th (riders nex.th.there ((nex.laz, x, f') :: rs))
  /-- the axis is not 0 -/
  ax : 1 ≤ axe
  /-- (RUN), second line: where `r` has no part at `axe`, the new code crashes on entry to the new block, with
  the trace of the entry -/
  crash : ∀ {σ : Type} (w : World σ) (d r : Noun) (fd fr : Form) (rs : List Rider),
    edit? axe d r = Option.none →
    RunS (gul := gul) w s' (jmp0 o) (riders o ((don, d, fd) :: (rcp, r, fr) :: rs)) = some (Tone.two w.trace)

set_option maxHeartbeats 1600000 in
/-- **(INTO), the law of `+into`** (Hoon line 6410) for a need with no entry at a soft label.  For the noun `x`
that is `r` with `d` at `axe`: the run of the new code from the new block under the need of the new part about
`d` and the need of the edited noun about `r` is the run of the old code from the target of the `next` under the
need about `x`.  Where `r` has no part at `axe`, the run of the new code is a crash on entry to the new block:
the look at `axe` that `+into-sure` adds (Hoon line 6356) fails. -/
theorem into_law {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {don rcp : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((don, rcp, o), s')) (hok : StOK s) (G : GoalN s nex.laz nex.th)
    (hN : NoSoftEnt s nex.laz) (hlax : laxOK nex.laz = true) : IntoPost (gul := gul) axe s s' nex don rcp o := by
  obtain ⟨rfl, i1, i2, T, M, k1, k2, k3⟩ := intoLS_inl h hok hN
  obtain ⟨g', so, sp⟩ := s'
  have i1' : so = s.soft := i1
  have i2' : sp = s.sofp := i2
  subst i1' i2'
  have M' : Inl axe (hopS s nex.th).g g' (⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T) := M
  have hstep0 : ∃ gb, intoSure axe nex.laz.sure s.g.bo (hopS s nex.th).g = some ((don.sure, rcp.sure), gb) := by
    cases M' with
    | @cons _ gb _ _ _ step rest => exact ⟨gb, step⟩
  clear M h
  obtain ⟨bt, hbt, hpar⟩ := G.th_blk
  have ht : nex.th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s nex.th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, G.th_args]) (by simp [finTargets]; exact G.th_soft)
  obtain ⟨lx0, lxe⟩ := laxOK_iff.1 hlax
  -- the splits and the entries of the need
  have hTk : ∀ t ∈ T, ∃ e ∈ nex.laz.ents, e.o = t.o ∧ e.sure = t.sur := fun t ht => by
    have hm : (t.o, t.sur) ∈ entKeys nex.laz.ents := by rw [← k1]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    exact ⟨e, he, congrArg Prod.fst hee, congrArg Prod.snd hee⟩
  have hTr : (⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt).flatMap Spt.regs = lazyRegs nex.laz := by
    rw [lazyRegs_eq, entries_keys, ← k1, List.flatMap_cons]
    congr 1
    unfold regsOf
    rw [List.map_map, List.flatMap_map]
    rfl
  have hTo : ∀ t ∈ (⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt),
      HoonMap.get s.sofp t.o = none ∧ HoonMap.get s.soft t.o = none := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨hok.sofp_none (Nat.le_refl _), hok.soft_none (Nat.le_refl _)⟩
    · obtain ⟨e, he, heo, _⟩ := hTk t ht
      have hno : HoonMap.get s.sofp t.o = none := by rw [← heo]; exact hN e he
      refine ⟨hno, ?_⟩
      rcases G.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) with ⟨_, hs⟩ | hs
      · rw [← heo]; exact hs
      · have hs' : (HoonMap.get s.sofp e.o).isSome = true := hs
        rw [heo, hno] at hs'; cases hs'
  have hlaxT : ∀ t ∈ (⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt), laxIn false t.sur.ned = true := by
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact lx0
    · obtain ⟨e, he, _, hes⟩ := hTk t ht
      rw [← hes]; exact lxe e he
  have hndT : ((⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt).flatMap Spt.regs).Nodup := by
    rw [hTr]; exact G.nodup
  obtain ⟨KK, hok', P, hunp, hKK, nN, rN, hrun⟩ := inl_law (gul := gul) axe _ (s := hopS s nex.th) M' hok1 hlaxT hndT
    (fun x hx => G.regs x (by rw [← hTr]; exact hx)) (fun x hx => G.ncond x (by rw [← hTr]; exact hx)) hTo
    (fun t ht o' c hc => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have h3 := hok.plain_lt (o := o') (c := c) hc
        have h4 := hok.last_lt (o := o') (c := c) hc
        show c.plain ≠ s.g.bo ∧ c.last ≠ s.g.bo
        omega
      · obtain ⟨e, he, heo, _⟩ := hTk t ht
        rw [← heo]
        exact ⟨(G.own.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) o' c hc).2.1.symm, (G.own.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩) o' c hc).1.symm⟩)
  have hbo : g'.bo = s.g.bo + 1 := congrArg (fun g : Gen TM => g.bo) P.rest
  have hcd : g'.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e
  have htg : g'.tags = s.g.tags := by
    have e := congrArg (fun g : Gen TM => g.tags) P.rest; exact e
  have hre' : s.g.re ≤ g'.re := P.re_le
  have U1 : ∀ x, HoonMap.get (unpM (hopS s nex.th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop nex.th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have frm : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) nex.laz whole, q.o ≠ x) →
      HoonMap.get (unpM g') x = HoonMap.get (unpM s.g) x := fun x hx hno => by
    rw [hunp x, U1, if_neg (Nat.ne_of_lt hx), hKK x (fun t ht e => by
      rcases List.mem_cons.1 ht with rfl | ht
      · have e' : s.g.bo = x := e
        omega
      · obtain ⟨e0, he0, heo, _⟩ := hTk t ht
        exact hno ⟨e0.o, e0.sure, A 0, whole⟩ (List.mem_map.2 ⟨e0, he0, rfl⟩) (heo.trans e))]
    cases HoonMap.get (unpM s.g) x <;> rfl
  have keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
      ∃ b', HoonMap.get (unpM g') x = some b' ∧ b'.par = b.par := fun x b hb => by
    have hx := unpM_lt hok (by rw [hb]; rfl)
    refine ⟨⟨b.par, KK x ++ b.body, b.fin⟩, ?_, rfl⟩
    rw [hunp x, U1, if_neg (Nat.ne_of_lt hx), hb]; rfl
  -- the registers of the two needs handed back
  have rH := regs_half (fun t => t.sh) don ⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ T rfl k2
  have rT := regs_half (fun t => t.st) rcp ⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ T rfl k3
  have hPerm : (lazyRegs don ++ lazyRegs rcp).Perm
      ((⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt).flatMap Spt.nregs) := by
    rw [rH, rT]
    exact perm_flatMap_append _ _ _
  have hregs : ∀ x ∈ lazyRegs don ++ lazyRegs rcp, x < g'.re ∧ (s.g.re ≤ x ∨ x ∈ lazyRegs nex.laz) := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.1 (hPerm.mem_iff.1 hx)
    obtain ⟨h1, h2⟩ := rN t ht x hxt
    exact ⟨h1, h2.imp_right (fun h3 => by rw [← hTr]; exact List.mem_flatMap.2 ⟨t, ht, h3⟩)⟩
  -- the requests of the halves at the splits of the entries
  have hEnt : ∀ (sel : Spt → Sure LS) (l : Lazy LS) (v : Noun) (f : Form),
      entKeys l.ents = (T.filter fun t => !sureEmpty (sel t)).map (fun t => (t.o, sel t)) →
      entries v l f = (T.map fun t => (⟨t.o, sel t, v, f⟩ : Req)).filter (fun q => !sureEmpty q.sur) := by
    intro sel l v f k
    rw [entries_keys, k, List.map_map, List.filter_map]
    rfl
  refine ⟨hok', rfl, rfl, rfl, hbo, hre', hcd, htg, frm, keep,
    ⟨_, by show HoonMap.get (unpM g') s.g.bo = _; rw [hunp, U1, if_pos rfl]; rfl, rfl⟩, ?_, hregs,
    hPerm.nodup_iff.2 nN, ?_, (by obtain ⟨gb0, hstep⟩ := hstep0; exact intoSure_ax hstep), ?_⟩
  · -- the entries of the halves
    intro q hq
    have hq' : ∃ t ∈ T, t.o = q.o := by
      rcases List.mem_append.1 hq with hq | hq
      · rw [hEnt (fun t => t.sh) don _ _ k2] at hq
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hq).1
        exact ⟨t, ht, rfl⟩
      · rw [hEnt (fun t => t.st) rcp _ _ k3] at hq
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hq).1
        exact ⟨t, ht, rfl⟩
    obtain ⟨t, ht, hto⟩ := hq'
    obtain ⟨e, he, heo, _⟩ := hTk t ht
    exact ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, heo.trans hto⟩
  · -- (RUN)
    intro σ w x d r fd fr rs hedit hW hN' hRA
    refine ⟨intoFormL axe fd fr (⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T), ?_⟩
    generalize hFd : intoFormL axe fd fr (⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T) = F
    have hRA' : RidersApart ((nex.laz, x, F) :: rs) :=
      (ridersApart_iff ((nex.laz, x, F) :: rs)).2
        ((ridersApart_iff ((nex.laz, A 0, whole) :: rs)).1 hRA)
    have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
    have hE : ∀ q ∈ ridersE ((nex.laz, x, F) :: rs), q.o < s.g.bo := by
      intro q hq
      rw [ridersE_cons] at hq
      rcases List.mem_append.1 hq with h | h
      · obtain ⟨q', hq', ho, _⟩ := entries_o h
        rw [← ho]; exact EntAt.lt hok (G.ent q' hq')
      · exact hN'.ridersE_lt hok q h
    rw [← hop_law hok nex.th G.th_args ⟨bt, hbt, hpar⟩ w _ hRA' hE bF]
    have hctx : ∀ q ∈ [] ++ riders s.g.bo rs ++ w.frames, ∀ z ∈ flattenNeed q.sur.ned,
        z < s.g.re ∧ z ∉ (⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt).flatMap Spt.regs := by
      intro q hq z hz
      rw [hTr]
      rw [List.nil_append] at hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨r, hr, hreg⟩ := riders_regs hq
        have hzr := hreg z hz
        exact ⟨(hN' r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 z hzr,
          fun hzl => (List.pairwise_cons.1 hRA).1 r hr z hzl hzr⟩
      · obtain ⟨_, h2⟩ := hW.frames q hq
        obtain ⟨h3, h4⟩ := h2 z hz
        exact ⟨h3, h4 nex.laz (by simp)⟩
    have rr := hrun w s.g.bo x d r fd fr [] (riders s.g.bo rs) hedit (hok.soft_none (Nat.le_refl _))
      ⟨_, by rw [U1, if_pos rfl], rfl⟩ hctx
    rw [List.nil_append, List.nil_append] at rr
    -- no request of a split is at a soft label
    have hlabN : ∀ q ∈ (⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt).flatMap (Spt.news d r fd fr),
        HoonMap.get s.sofp q.o = none := by
      intro q hq
      obtain ⟨t, ht, hq⟩ := List.mem_flatMap.1 hq
      simp only [Spt.news, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl <;> exact (hTo t ht).1
    have hlabT : ∀ (sel : Spt → Sure LS) (v : Noun) (f : Form),
        ∀ q ∈ (T.map fun t => (⟨t.o, sel t, v, f⟩ : Req)), HoonMap.get s.sofp q.o = none := by
      intro sel v f q hq
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
      exact (hTo t (List.mem_cons_of_mem _ ht)).1
    have hbo_no : HoonMap.get s.sofp s.g.bo = none := hok.sofp_none (Nat.le_refl _)
    have nop : ∀ (L : List Req), ∀ q ∈ L, (!sureEmpty q.sur) = false → ∀ m, fillReq m q = some m :=
      fun L q _ hq m => fillReq_empty m q.o q.sur q.v q.f (by simpa using hq)
    -- the side of the halves
    have eL : RunS (gul := gul) w ⟨g', s.soft, s.sofp⟩ (jmp0 s.g.bo) (riders s.g.bo ((don, d, fd) :: (rcp, r, fr) :: rs)) =
        RunS (gul := gul) w ⟨g', s.soft, s.sofp⟩ (jmp0 s.g.bo)
          ((⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt).flatMap (Spt.news d r fd fr) ++
            riders s.g.bo rs) := by
      rw [riders_cons, riders_cons, about_eq, about_eq, hEnt (fun t => t.sh) don d fd k2,
        hEnt (fun t => t.st) rcp r fr k3]
      refine RunS_reqEq w _ ?_ ?_
      · have a1 : ReqEq
            (((⟨s.g.bo, don.sure, d, fd⟩ : Req) ::
                (T.map fun t => (⟨t.o, t.sh, d, fd⟩ : Req)).filter (fun q => !sureEmpty q.sur)) ++
              (((⟨s.g.bo, rcp.sure, r, fr⟩ : Req) ::
                (T.map fun t => (⟨t.o, t.st, r, fr⟩ : Req)).filter (fun q => !sureEmpty q.sur)) ++
                riders s.g.bo rs))
            (((⟨s.g.bo, don.sure, d, fd⟩ : Req) :: (T.map fun t => (⟨t.o, t.sh, d, fd⟩ : Req))) ++
              (((⟨s.g.bo, rcp.sure, r, fr⟩ : Req) :: (T.map fun t => (⟨t.o, t.st, r, fr⟩ : Req))) ++
                riders s.g.bo rs)) :=
          ReqEq.append (ReqEq.cons_fill rfl (fun _ => rfl) (reqEq_filter _ _ (nop _)))
            (ReqEq.append (ReqEq.cons_fill rfl (fun _ => rfl) (reqEq_filter _ _ (nop _))) (ReqEq.refl _))
        have a2 : ReqEq
            (((⟨s.g.bo, don.sure, d, fd⟩ : Req) :: (T.map fun t => (⟨t.o, t.sh, d, fd⟩ : Req))) ++
              ((⟨s.g.bo, rcp.sure, r, fr⟩ : Req) :: (T.map fun t => (⟨t.o, t.st, r, fr⟩ : Req))))
            ((⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt).flatMap (Spt.news d r fd fr)) :=
          (reqEq_of_perm (perm_news d r fd fr (⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T))
            (pairwise_of_nodup (by rw [regsOf_news]; exact nN))).symm
        refine a1.trans ?_
        rw [← List.append_assoc]
        exact ReqEq.append a2 (ReqEq.refl _)
      · show labs s _ = labs s _
        rw [labs_append, labs_append, labs_append,
          labs_nil_of (rq := (⟨s.g.bo, don.sure, d, fd⟩ : Req) :: _) (fun q hq => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hbo_no
            · exact hlabT _ _ _ q (List.mem_filter.1 hq).1),
          labs_nil_of (rq := (⟨s.g.bo, rcp.sure, r, fr⟩ : Req) :: _) (fun q hq => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hbo_no
            · exact hlabT _ _ _ q (List.mem_filter.1 hq).1),
          labs_nil_of hlabN]
        rfl
    -- the side of the need
    have eR : RunS (gul := gul) w (hopS s nex.th) (jmp0 s.g.bo)
          ((⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt).map (Spt.oldI axe x fd fr) ++
            riders s.g.bo rs) =
        RunS (gul := gul) w (emitS s ⟨[], [], Termin.hop nex.th⟩) (jmp0 s.g.bo)
          (riders s.g.bo ((nex.laz, x, F) :: rs)) := by
      rw [riders_cons, about_eq, entries_keys, ← k1, List.map_map]
      refine RunS_reqEq w _ (ReqEq.append ?_ (ReqEq.refl _)) ?_
      · show ReqEq ((⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt).map fun t =>
            (⟨t.o, t.sur, x, intoForm fd fr axe t.sur.ned⟩ : Req))
          ((⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt).map fun t =>
            (⟨t.o, t.sur, x, F⟩ : Req))
        subst hFd
        exact reqEq_forms _ _ _ _ (intoFormL_in axe fd fr _ hndT)
      · show labs s _ = labs s _
        rw [labs_append, labs_append,
          labs_nil_of (rq := (⟨s.g.bo, nex.laz.sure, don.sure, rcp.sure⟩ :: T : List Spt).map
            (Spt.oldI axe x fd fr)) (fun q hq => by
            obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
            exact (hTo t ht).1),
          labs_nil_of (rq := (⟨s.g.bo, nex.laz.sure, x, F⟩ : Req) :: _) (fun q hq => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hbo_no
            · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
              exact (hTo t (List.mem_cons_of_mem _ ht)).1)]
    exact eL.trans (rr.trans eR)

  · -- the edited noun has no part at the axis: the look at the axis fails at the new block
    intro σ w d r fd fr rs hno
    obtain ⟨gb0, hstep⟩ := hstep0
    obtain ⟨lr, _, hlr, _⟩ := intoSure_some hstep
    have hne1 : axe ≠ 1 := fun e => by rw [e, edit?_one] at hno; cases hno
    have hsl : (slot? axe r).isSome = false := by
      cases hsl' : (slot? axe r).isSome with
      | false => rfl
      | true =>
        have := IntoLook.edit_isSome (x := d) hsl'
        rw [hno] at this; cases this
    have hq : ∀ m, fillReq m ⟨s.g.bo, rcp.sure, r, fr⟩ = Option.none := by
      intro m
      unfold fillReq
      rw [if_neg]
      intro hall
      have hall' := List.all_eq_true.1 hall axe (by
        show axe ∈ HoonSet.toList rcp.sure.lok
        rw [hlr, if_neg hne1]; exact (HoonSet.mem_put lr axe axe).2 (Or.inl rfl))
      rw [hsl] at hall'; cases hall'
    obtain ⟨b0, hb0, hp0⟩ : ∃ b, HoonMap.get (unpM g') s.g.bo = some b ∧ b.par = [] :=
      ⟨_, by show HoonMap.get (unpM g') s.g.bo = _; rw [hunp, U1, if_pos rfl]; rfl, rfl⟩
    refine RunS_entry_crash w s.g.bo b0 _ hb0 hp0 (hok.soft_none (Nat.le_refl _)) ?_
    refine fills_none_has _ _ ⟨s.g.bo, rcp.sure, r, fr⟩ (List.mem_filter.2 ⟨List.mem_append_left _ ?_, by simp⟩) hq
    rw [riders_cons, riders_cons, about_eq, about_eq]
    simp

/-! ## (JUMPS) of `+into`: the steps keep the terminators (since 2026-12-17, Fable; `FinKeep` of `RunSplit.lean`) -/

theorem FK.intoLoop (o : Nat) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole),
    FK (intoLoop o axe ned tack ops : CM TM (Need × Need)) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    intro ned tack ops g a g' h
    by_cases h1 : axe ≤ 1
    · unfold Comp.intoLoop at h
      rw [dif_pos h1] at h
      obtain ⟨u, g1, e1, h⟩ := bindC_some h
      have h' : some ((ned, rollTack tack), g1) = some (a, g') := h
      cases h'
      exact FK.addOps _ _ g u _ e1
    · have hm : mas axe < axe := mas_lt axe (by omega)
      unfold Comp.intoLoop at h
      rw [dif_neg h1] at h
      cases ned with
      | none => exact ih _ hm _ _ _ g a g' h
      | this r =>
        obtain ⟨l, g1, e1, h⟩ := bindC_some h
        obtain ⟨r', g2, e2, h⟩ := bindC_some h
        exact ((FK.re g l g1 e1).trans (FK.re g1 r' g2 e2)).trans (ih _ hm _ _ _ g2 a g' h)
      | pair p q => exact ih _ hm _ _ _ g a g' h
      | both r hh t =>
        obtain ⟨l, g1, e1, h⟩ := bindC_some h
        obtain ⟨r', g2, e2, h⟩ := bindC_some h
        exact ((FK.mustAt _ _ g l g1 e1).trans (FK.mustAt _ _ g1 r' g2 e2)).trans (ih _ hm _ _ _ g2 a g' h)
      | lax g0 r hh t => exact ih _ hm _ _ _ g a g' h

theorem FK.intoNeed (axe : Nat) (ned : Need) (o : Nat) : FK (intoNeed axe ned o : CM TM (Need × Need)) := by
  intro g a g' h
  unfold Comp.intoNeed at h
  by_cases h0 : axe = 0
  · rw [if_pos h0] at h
    have h' : (none : Option ((Need × Need) × Gen TM)) = some (a, g') := h
    cases h'
  · rw [if_neg h0] at h
    by_cases h1 : axe = 1
    · rw [if_pos h1] at h
      have h' : some ((ned, Need.none), g) = some (a, g') := h
      cases h'; exact FinKeep.refl _
    · rw [if_neg h1] at h
      exact FK.intoLoop o axe ned [] [] g a g' h

theorem FK.intoSure (axe : Nat) (sur : Sure LS) (o : Nat) : FK (intoSure axe sur o : CM TM (Sure LS × Sure LS)) :=
  fun g a g' h => by
    obtain ⟨_, _, _, hn⟩ := intoSure_some (axe := axe) (sur := sur) (sd := a.1) (sr := a.2) (o := o) (g := g)
      (g' := g') h
    exact FK.intoNeed _ _ _ g _ g' hn

/-- The loop of `+soft-into` makes pieces at new labels: the blocks are as they were. -/
theorem softIntoLoop_fk (p : SoftPart) (way : LazyWay) (bd : List (LazyEnt LS)) :
    ∀ (rut : Nat) (ned : Need) (s : Nat) (out : List (LazyEnt LS)) (st st' : GenSf TM)
      (res : List (LazyEnt LS) × List (LazyEnt LS)), 1 ≤ s →
      softIntoLoop p way bd ned s rut out st = some (res, st') → FinKeep st.g.blocks st'.g.blocks := by
  intro rut
  induction rut using Nat.strongRecOn with
  | _ rut ih =>
    intro ned s out st st' res hs h
    by_cases h1 : rut ≤ 1
    · unfold softIntoLoop at h
      rw [dif_pos h1] at h
      have h' : some ((bd, out), st) = some (res, st') := h
      cases h'; exact FinKeep.refl _
    · cases ned with
      | pair pn qn =>
        obtain ⟨b, st1, d, e, _, hrest⟩ := softIntoLoop_pair (by omega) hs rfl h
        have eb : st1.g.blocks = st.g.blocks := mkPiece_blocks e
        have f := ih _ (mas_lt rut (by omega)) _ _ _ _ _ _
          (Nat.le_trans (by omega : 1 ≤ 2 * s) (Nat.le_add_right _ _)) hrest
        rw [eb] at f; exact f
      | none =>
        unfold softIntoLoop at h
        rw [dif_neg h1] at h
        have h' : some ((bd, out), st) = some (res, st') := h
        cases h'; exact FinKeep.refl _
      | this r =>
        unfold softIntoLoop at h
        rw [dif_neg h1] at h
        have h' : (none : Option ((List (LazyEnt LS) × List (LazyEnt LS)) × GenSf TM)) = some (res, st') := h
        cases h'
      | both r hh t =>
        unfold softIntoLoop at h
        rw [dif_neg h1] at h
        have h' : (none : Option ((List (LazyEnt LS) × List (LazyEnt LS)) × GenSf TM)) = some (res, st') := h
        cases h'
      | lax g r hh t =>
        unfold softIntoLoop at h
        rw [dif_neg h1] at h
        have h' : (none : Option ((List (LazyEnt LS) × List (LazyEnt LS)) × GenSf TM)) = some (res, st') := h
        cases h'

/-- `+soft-into` keeps the terminators. -/
theorem softInto_fk {e : LazyEnt LS} {axe : Nat} {s s' : GenSf TM} {bd out : List (LazyEnt LS)}
    (h : softInto e axe s = some ((bd, out), s')) : FinKeep s.g.blocks s'.g.blocks := by
  obtain ⟨p, don, rec, g1, dd, dl, bd', bl, s3, sl, _, _, hs, e3, _, e4, _, hl⟩ := softInto_eq h
  have f1 := FK.intoSure axe e.sure p.o s.g (don, rec) g1 hs
  have b3 : s3.g.blocks = g1.blocks := mkPiece_blocks e3
  have b4 : sl.g.blocks = s3.g.blocks := mkPiece_blocks e4
  have f2 := softIntoLoop_fk p e.way bd' axe rec.ned 1 bl sl s' (bd, out) (Nat.le_refl _) hl
  rw [b4, b3] at f2
  exact f1.trans f2

/-! ## (DEFS) of `+into` (since 2026-12-17, Fable) -/

/-- **The ops of `+into-need` define registers of the need that is edited or new ones, and none of the two
needs it gives.**  (A new register here was made by a split on the way down and is taken apart by a deeper
one; no need that is handed back names it.) -/
theorem IntoL.dfs : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {C Mu : List Pole},
    IntoL N M axe ned nd sibs C Mu → (flattenNeed ned).Nodup → (∀ z ∈ flattenNeed ned, z < N) →
    ∀ p ∈ C ++ Mu, ∀ d, Opt.aliasDst p = some d →
      (d ∈ flattenNeed ned ∨ N ≤ d) ∧ d < M ∧ d ∉ flattenNeed nd ++ flattenNeed (rollSibs sibs) := by
  intro N M axe ned nd sibs C Mu I
  induction I with
  | stop N axe ned h1 =>
    intro hnd hreg p hp
    cases hp
  | step N N1 M axe hb ned nh nt c mm nd sibs C Mu h2 eh S hN hnd' hregs hK hc hm I ih =>
    intro hnd hreg p hp d hd
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
    have hcont : (flattenNeed (if hb then nh else nt)).Nodup ∧ (∀ z ∈ flattenNeed (if hb then nh else nt), z < N1) ∧
        (∀ z ∈ flattenNeed (if hb then nh else nt), z ∈ flattenNeed ned ∨ N ≤ z) ∧
        (∀ z ∈ flattenNeed (if hb then nh else nt), z ∈ flattenNeed nh ++ flattenNeed nt) ∧
        (∀ z ∈ flattenNeed (if hb then nt else nh), z ∈ flattenNeed nh ++ flattenNeed nt) ∧
        (∀ z ∈ flattenNeed (if hb then nt else nh), z < N1 ∧ z ∉ flattenNeed (if hb then nh else nt)) := by
      cases hb
      · exact ⟨n2, fun z hz => hregs z (List.mem_append_right _ hz), fun z hz => S.regs z (List.mem_append_right _ hz),
          fun z hz => List.mem_append_right _ hz, fun z hz => List.mem_append_left _ hz,
          fun z hz => ⟨hregs z (List.mem_append_left _ hz), fun h' => n3 z hz z h' rfl⟩⟩
      · exact ⟨n1, fun z hz => hregs z (List.mem_append_left _ hz), fun z hz => S.regs z (List.mem_append_left _ hz),
          fun z hz => List.mem_append_left _ hz, fun z hz => List.mem_append_right _ hz,
          fun z hz => ⟨hregs z (List.mem_append_right _ hz), fun h' => n3 z h' z hz rfl⟩⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcont
    obtain ⟨f1, _, f3, _, _⟩ := I.facts c1 c2
    have hperm : (flattenNeed nd ++ flattenNeed (rollSibs ((hb, if hb then nt else nh) :: sibs))).Perm
        ((flattenNeed nd ++ flattenNeed (rollSibs sibs)) ++ flattenNeed (if hb then nt else nh)) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ (side_perm hb (rollSibs sibs) _)
    have hp' : p ∈ C ++ Mu ∨ p ∈ c ++ mm := by
      simp only [List.mem_append] at hp ⊢
      rcases hp with (hp | hp) | (hp | hp)
      · exact Or.inl (Or.inl hp)
      · exact Or.inr (Or.inl hp)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr (Or.inr hp)
    rcases hp' with hp' | hp'
    · obtain ⟨g1, g2, g3⟩ := ih c1 c2 p hp' d hd
      refine ⟨g1.elim (c3 d) (fun h1 => Or.inr (Nat.le_trans hN h1)), g2, fun hm => ?_⟩
      rcases List.mem_append.1 (hperm.mem_iff.1 hm) with hm | hm
      · exact g3 hm
      · obtain ⟨h4, h5⟩ := c6 d hm
        rcases g1 with g1 | g1
        · exact h5 g1
        · omega
    · obtain ⟨g1, g2⟩ := S.dfs hnd hreg p hp' d hd
      have hdN := hreg d g1
      refine ⟨Or.inl g1, by omega, fun hm => ?_⟩
      rcases List.mem_append.1 (hperm.mem_iff.1 hm) with hm | hm
      · rcases (f3 d hm).2 with h3 | h3
        · exact g2 (c4 d h3)
        · omega
      · exact g2 (c5 d hm)

/-- **(DEFS) of one step of `+into`** at a block: the state after is well formed, and a register that nothing
writes is written by nothing after, when it is a register of one of the two needs handed back, or an old
register that the need does not name, or a register that the step did not make. -/
theorem into_step_nodef {s : GenSf TM} {gb : Gen TM} {axe o : Nat} {sur sd sr : Sure LS} (hok : StOK s)
    (hs : intoSure axe sur o s.g = some ((sd, sr), gb))
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < s.g.re)
    (hnc : ∀ x ∈ flattenNeed sur.ned, HoonMap.get s.g.cond x = none)
    (hts : HoonMap.get s.soft o = none)
    (hpo : ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ o ∧ c.last ≠ o) :
    StOK ⟨gb, s.soft, s.sofp⟩ ∧ gb.cond = s.g.cond ∧ gb.bo = s.g.bo ∧ s.g.re ≤ gb.re ∧
    (∀ z ∈ flattenNeed sd.ned ++ flattenNeed sr.ned, z < gb.re ∧ (z ∈ flattenNeed sur.ned ∨ s.g.re ≤ z)) ∧
    ∀ x, NoDef s x → (x ∈ flattenNeed sd.ned ++ flattenNeed sr.ned ∨ (x < s.g.re ∧ x ∉ flattenNeed sur.ned) ∨
        gb.re ≤ x) → NoDef ⟨gb, s.soft, s.sofp⟩ x := by
  obtain ⟨lr, hl, hlr, hn⟩ := intoSure_some hs
  obtain ⟨_, sibs, C, Mu, I, enr, P0⟩ := intoNeed_specL hn hok.nodrop hnd hlt
  obtain ⟨_, _, hregn0, hKf, _⟩ := I.facts hnd hlt
  have hregn : ∀ z ∈ flattenNeed sd.ned ++ flattenNeed sr.ned,
      z < gb.re ∧ (z ∈ flattenNeed sur.ned ∨ s.g.re ≤ z) := by rw [enr]; exact hregn0
  have P : Prep (at1 o (C ++ Mu)) s.g gb := P0
  have hcK : ∀ x, ∀ p ∈ at1 o (C ++ Mu) x, p ∈ C ++ Mu := fun x p hp => by
    unfold at1 at hp
    by_cases hx : x = o
    · rw [if_pos hx] at hp; exact hp
    · rw [if_neg hx] at hp; cases hp
  have hunp := unpM_prep P (fun x p hp y hy => by
    rcases ((hKf p (hcK x p hp)).2 y hy).2 with h | h
    · exact hnc y h
    · exact cond_none_of_ge hok h)
  have hok' : StOK ⟨gb, s.soft, s.sofp⟩ :=
    StOK_prep hok P (fun x p hp y hy => ((hKf p (hcK x p hp)).2 y hy).1) (NoPl.at1 hts hpo)
  refine ⟨hok', by have e := congrArg (fun g : Gen TM => g.cond) P.rest; exact e,
    by have e := congrArg (fun g : Gen TM => g.bo) P.rest; exact e, P.re_le, hregn, fun x hN hx => ?_⟩
  refine hN.prepU (s' := ⟨gb, s.soft, s.sofp⟩) rfl (at1 o (C ++ Mu)) hunp (fun o' p hp d hd e => ?_)
  obtain ⟨h1, h2, h3⟩ := I.dfs hnd hlt p (hcK o' p hp) d hd
  rw [e] at h1 h2 h3
  rcases hx with hx | hx | hx
  · rw [enr] at hx; exact h3 hx
  · rcases h1 with h1 | h1
    · exact hx.2 h1
    · omega
  · omega

end Formalization.SkaModel.RunSpec
