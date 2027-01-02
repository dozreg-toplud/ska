import proofs.Total.RetFrom
import proofs.Total.FinKeep
import proofs.Sound.Run.RunDoneNext

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The statement of the induction on the nomm at mono `|`, and its leaf cases

`RunKeeps env snd nm` is what the induction proves of one nomm: from every state with `Fresh`, toward every goal
whose need has `GoalOK`, `runLCS2` RETURNS, and what it leaves has `RunPost`:

* `keeps`, `fresh`, `need`: the frame `KeepsF`, `Fresh` of the new state, `GoalOK` of the need handed back
  (so (LOOK0), "every entry at a block with a tag", (SOFT-SANE) and the other clauses are KEPT, not assumed).
* `retire` (RETIRE): a soft label that named a part before and does not afterwards is the label of an entry of
  the goal.  A case retires only the labels it was handed.
* `origin` (ORIGIN): an entry of the need handed back that is at a soft label is at a new label (not below the
  old `bo-gen`) or at the label of an entry of the goal.

(RETIRE) and (ORIGIN) are what carries the clauses of a need that WAITS across the sub-run of another formula
(the case `[p q]`: the need of the head waits while `q` is compiled toward the need of the tail).  `+split` hands
a plain label to both halves (`splitEnt`: both entries at the block of the entry), and a soft label to one need
only (`+soft-split` retires it and names each half anew), so the two needs can share plain labels and no soft
label: `SoftApart`.  `GoalOK.across` and `SoftApart.post` are the two transport lemmas.

Proved here: the transport lemmas, `+mede` with the labels it retires (`medeLS_sharp`), and the cases `[%1 k]`
and `[%0 ax]` (`runKeeps_n1`, `runKeeps_n0`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-- The entries of the need of a goal. -/
def goalEnts : CGoalL LS → List (LazyEnt LS)
  | CGoalL.next laz _ => laz.ents
  | _ => []

/-- (RETIRE): a label that named a part before names the same part afterwards, or is the label of one of the
entries `es`. -/
def Retire (s s' : GenSf TM) (es : List (LazyEnt LS)) : Prop :=
  ∀ l p, HoonMap.get s.sofp l = some p → HoonMap.get s'.sofp l = some p ∨ ∃ e ∈ es, e.o = l

/-- (ORIGIN): an entry of `es'` at a soft label is at a label that is not below the old `bo-gen`, or at the label
of one of the entries `es`. -/
def Origin (s s' : GenSf TM) (es es' : List (LazyEnt LS)) : Prop :=
  ∀ e' ∈ es', (∃ p, HoonMap.get s'.sofp e'.o = some p) → s.g.bo ≤ e'.o ∨ ∃ e ∈ es, e.o = e'.o

/-- Two lists of entries share no soft label. -/
def SoftApart (s : GenSf TM) (es gs : List (LazyEnt LS)) : Prop :=
  ∀ e ∈ es, ∀ g ∈ gs, e.o = g.o → HoonMap.get s.sofp e.o = none

/-- The registers of the need of a goal. -/
def goalRegs : CGoalL LS → List Nat
  | CGoalL.next laz _ => lazRegs laz
  | _ => []

/-! ## (TH): the jumps of a goal -/

/-- `+emit`, with all it does to the counters. -/
theorem emit_retT (b : Blob) (g : Gen TM) (hf : FinB g b) :
    Ret (emit b : CM TM Nat) g (fun o g' => KeepsR g g' ∧ o = g.bo ∧ Blk g' o ∧ g'.re = g.re ∧
      g'.bo = g.bo + 1) := by
  refine ((emit_retR b g hf).of_law (Q := fun _ g' => g'.bo = g.bo + 1) fun o g' e => ?_).mono
    fun _ g' h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩
  have e' : some (g.bo, (if g.drop = true then { g with bo := g.bo + 1 }
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b })) = some (o, g') := e
  cases e'
  split <;> rfl

/-- (TH): a jump of a goal has no argument and goes to a block below `bo-gen` that is no soft label
(`+collapse-lazy-atom` asserts the first, puts ops into the block, and its gate reads `sofp.gen` there). -/
structure ThOK (s : GenSf TM) (th : Jmp) : Prop where
  args : th.args = []
  blk : Blk s.g th.there
  plain : HoonMap.get s.sofp th.there = none
  old : th.there < s.g.bo

theorem ThOK.keepF {s s' : GenSf TM} {th : Jmp} (h : ThOK s th) (k : KeepsF s s') : ThOK s' th :=
  ⟨h.args, h.blk.keep k.g.keep, (by
    cases hq : HoonMap.get s'.sofp th.there with
    | none => rfl
    | some p =>
      have := k.sofp _ h.old p hq
      rw [h.plain] at this; cases this),
    Nat.lt_of_lt_of_le h.old k.g.keep.bo⟩

/-- A hop to the jump of a goal is a block that `+emit` takes. -/
theorem ThOK.hop {s : GenSf TM} {th : Jmp} {par : List Nat} {body : List Pole} (h : ThOK s th) :
    FinB s.g ⟨par, body, Termin.hop th⟩ := FinB.hop h.blk h.args

/-- The jump to a block that has just been made. -/
theorem ThOK.fresh {s s' : GenSf TM} (hf : Fresh s) (k : KeepsL s s') (hb : Blk s'.g s.g.bo)
    (hlt : s.g.bo < s'.g.bo) : ThOK s' (jmp0 s.g.bo) :=
  ⟨rfl, hb, (by rw [k.sofp]; exact (hf _ (Nat.le_refl _)).1), hlt⟩

/-- What a case of `+run` is given with its goal: `GoalOK` of the need and (TH) of the jump; (TH) of the two
jumps of a goal `%pick`. -/
def GoalPre (s : GenSf TM) : CGoalL LS → Prop
  | CGoalL.next laz th => GoalOK s laz ∧ ThOK s th
  | CGoalL.pick z o => ThOK s z ∧ ThOK s o
  | CGoalL.done => True

theorem GoalPre.next {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (h1 : GoalOK s laz) (h2 : ThOK s th) :
    GoalPre s (CGoalL.next laz th) := And.intro h1 h2

theorem GoalPre.pick {s : GenSf TM} {z o : Jmp} (h1 : ThOK s z) (h2 : ThOK s o) :
    GoalPre s (CGoalL.pick z o) := And.intro h1 h2

theorem GoalPre.goalB {s : GenSf TM} {goal : CGoalL LS} (h : GoalPre s goal) : GoalB s.g goal := by
  cases goal with
  | next laz th => exact ⟨h.2.blk, h.2.args⟩
  | pick z o => exact ⟨⟨h.1.blk, h.1.args⟩, h.2.blk, h.2.args⟩
  | done => trivial

/-- The jump handed back by a leaf goes to the block it has just made. -/
def ThNew (g g' : Gen TM) (th : Jmp) : Prop := th = jmp0 g.bo ∧ Blk g' g.bo ∧ g.bo < g'.bo

theorem ThNew.ok {s s' : GenSf TM} {th : Jmp} (h : ThNew s.g s'.g th) (hf : Fresh s) (k : KeepsL s s') :
    ThOK s' th := by
  obtain ⟨e, hb, hlt⟩ := h
  rw [e]; exact ThOK.fresh hf k hb hlt

theorem bombL_th (miss : Option Nat) (g : Gen TM) (hm : ∀ x, miss = some x → Blk g x) :
    Ret (bombL miss : CM TM (NextL LS)) g (fun r g' => KeepsR g g' ∧ r.laz = ofSure Sure.bunt ∧
      ThNew g g' r.th) := by
  refine Ret.bind (emit_retT _ g (FinB.bom hm)) fun o g2 h2 => ?_
  obtain ⟨k2, ho, hb, -, hbo⟩ := h2
  subst ho
  exact Ret.pure ⟨k2, rfl, rfl, hb, by omega⟩

/-- `+simple-next` with the jump: the goal's own, from the same state, or to a new block. -/
theorem simpleNextL_retT (goal : CGoalL LS) (g : Gen TM) (hgb : GoalB g goal) :
    Ret (simpleNextL goal : CM TM (NextL LS)) g (fun nex g' => KeepsR g g' ∧
      ((∃ laz th, goal = CGoalL.next laz th ∧ nex = ⟨laz, th⟩ ∧ g' = g) ∨
        ∃ r, nex = ⟨ofSure (lazyReg r), jmp0 g.bo⟩ ∧ r < g'.re ∧ g.re ≤ r ∧ Blk g' g.bo ∧
          g'.bo = g.bo + 1)) := by
  cases goal with
  | next laz th => exact Ret.pure ⟨KeepsR.refl g, Or.inl ⟨laz, th, rfl, rfl, rfl⟩⟩
  | done =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retT _ _ (FinB.leaf rfl rfl)) fun o g2 h2 => ?_
    obtain ⟨k2, ho, hb, hre, hbo⟩ := h2
    have ho' : o = g.bo := ho
    subst ho'
    have hre' : g2.re = g.re + 1 := hre
    have hbo' : g2.bo = g.bo + 1 := hbo
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans k2, Or.inr ⟨g.re, rfl, by omega, Nat.le_refl _, hb, hbo'⟩⟩
  | pick z o =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retT _ _ (GoalB.brn hgb)) fun o' g2 h2 => ?_
    obtain ⟨k2, ho, hb, hre, hbo⟩ := h2
    have ho' : o' = g.bo := ho
    subst ho'
    have hre' : g2.re = g.re + 1 := hre
    have hbo' : g2.bo = g.bo + 1 := hbo
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans k2, Or.inr ⟨g.re, rfl, by omega, Nat.le_refl _, hb, hbo'⟩⟩

/-- A need of registers with no entry is a need of a goal. -/
theorem GoalOK.ned {s : GenSf TM} {ned : Need} (hp : NoPNN ned) (hn : (flattenNeed ned).Nodup)
    (hr : ∀ r ∈ flattenNeed ned, r < s.g.re) : GoalOK s (ofSure ⟨ned, HoonSet.empty⟩) :=
  GoalOK.of_sure (fun h => HoonSet.mem_empty 0 h) ⟨hn, hr⟩ hp

theorem lazRegs_ned (ned : Need) : lazRegs (ofSure ⟨ned, HoonSet.empty⟩ : Lazy LS) = flattenNeed ned := by
  simp [lazRegs, regsE, ofSure]

/-- **`+done-next`** returns: a need of new registers with no entry, and the jump to a new block.  The crash on a
shape without a register is not reached: a shape has a register. -/
theorem doneNext_retT (ret : Rets) (g : Gen TM) :
    Ret (doneNext ret : CM TM (NextL LS)) g (fun nex g' => KeepsR g g' ∧
      ∃ ned, nex = ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 g.bo⟩ ∧ NoPNN ned ∧ (flattenNeed ned).Nodup ∧
        (∀ r ∈ flattenNeed ned, g.re ≤ r ∧ r < g'.re) ∧ Blk g' g.bo ∧ g'.bo = g.bo + 1) := by
  cases ret with
  | one =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retT _ _ (FinB.leaf rfl rfl)) fun o g2 h2 => ?_
    obtain ⟨k2, ho, hb, hre, hbo⟩ := h2
    have ho' : o = g.bo := ho
    subst ho'
    have hre' : g2.re = g.re + 1 := hre
    have hbo' : g2.bo = g.bo + 1 := hbo
    refine Ret.pure ⟨(OnlyRe.step g).keepsR.trans k2, Need.this g.re, rfl, trivial, by simp [flattenNeed],
      fun r hr => ?_, hb, hbo'⟩
    have : r = g.re := by simpa [flattenNeed] using hr
    omega
  | pair p q =>
    have hN : Ret (retsNeed (Rets.pair p q) : CM TM Need) g (fun ned g1 =>
        ned = partsNeed (Rets.pair p q) g.re ∧ g1 = { g with re := g.re + (Rets.pair p q).size }) :=
      ⟨_, _, retsNeed_eq (Rets.pair p q) g, rfl, rfl⟩
    refine Ret.bind hN fun ned g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    have hne : flattenNeed (partsNeed (Rets.pair p q) g.re) ≠ [] := by
      intro h
      have hl := congrArg List.length h
      rw [partsNeed_regs, List.length_range'] at hl
      have := rets_size_pos (Rets.pair p q)
      simp at hl
      omega
    show Ret (if flattenNeed (partsNeed (Rets.pair p q) g.re) = [] then _ else _) _ _
    rw [ite_eq_right hne]
    refine Ret.bind (emit_retT _ _ (FinB.leaf rfl rfl)) fun o g2 h2 => ?_
    obtain ⟨k2, ho, hb, hre, hbo⟩ := h2
    have ho' : o = g.bo := ho
    subst ho'
    have hre' : g2.re = g.re + (Rets.pair p q).size := hre
    have hbo' : g2.bo = g.bo + 1 := hbo
    have k1 : KeepsR g { g with re := g.re + (Rets.pair p q).size } :=
      (show OnlyRe g { g with re := g.re + (Rets.pair p q).size } from ⟨_, Nat.le_add_right _ _, rfl⟩).keepsR
    refine Ret.pure ⟨k1.trans k2, partsNeed (Rets.pair p q) g.re, rfl, partsNeed_norm _ _, ?_, fun r hr => ?_, hb,
      hbo'⟩
    · rw [partsNeed_regs]; exact List.nodup_range'
    · have := partsNeed_mem hr
      omega

/-- **`+simple-next` of a function that returns in the shape `mine`**: the goal's own need and jump, from the same
state, or a need of new registers with no entry and the jump to a new block. -/
theorem simpleNextM_retT (mine : Rets) (goal : CGoalL LS) (g : Gen TM) (hgb : GoalB g goal) :
    Ret (simpleNextM mine goal : CM TM (NextL LS)) g (fun nex g' => KeepsR g g' ∧
      ((∃ laz th, goal = CGoalL.next laz th ∧ nex = ⟨laz, th⟩ ∧ g' = g) ∨
        ∃ ned, nex = ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 g.bo⟩ ∧ NoPNN ned ∧ (flattenNeed ned).Nodup ∧
          (∀ r ∈ flattenNeed ned, g.re ≤ r ∧ r < g'.re) ∧ Blk g' g.bo ∧ g'.bo = g.bo + 1)) := by
  have old : Ret (simpleNextL goal : CM TM (NextL LS)) g (fun nex g' => KeepsR g g' ∧
      ((∃ laz th, goal = CGoalL.next laz th ∧ nex = ⟨laz, th⟩ ∧ g' = g) ∨
        ∃ ned, nex = ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 g.bo⟩ ∧ NoPNN ned ∧ (flattenNeed ned).Nodup ∧
          (∀ r ∈ flattenNeed ned, g.re ≤ r ∧ r < g'.re) ∧ Blk g' g.bo ∧ g'.bo = g.bo + 1)) :=
    (simpleNextL_retT goal g hgb).mono fun nex g' h => ⟨h.1, h.2.imp id fun ⟨r, e, hr, hge, hb, hbo⟩ =>
      ⟨Need.this r, e, trivial, by simp [flattenNeed], fun x hx => by
        have : x = r := by simpa [flattenNeed] using hx
        omega, hb, hbo⟩⟩
  cases mine with
  | one => exact old
  | pair p q =>
    cases goal with
    | done => exact (doneNext_retT (Rets.pair p q) g).mono fun nex g' h => ⟨h.1, Or.inr h.2⟩
    | next laz th => exact old
    | pick z o => exact old

/-- **The returning leaves fit the shape of the function**: `[%3]`, `[%4]` and `[%5]` hand back an atom, so under
the goal `%done` they stand only in a function that returns one noun (the asserts `?> =(~ mine)` of `+run`).  The
clause follows the goal `%done` down the formula: both branches of `%6`, the second formula of `%7`, the formula
under a hint that `+run` hands the goal on to. -/
def DoneFit (mine : Rets) : Nomm → Prop
  | Nomm.n3 _ => mine = Rets.one
  | Nomm.n4 _ => mine = Rets.one
  | Nomm.n5 _ _ => mine = Rets.one
  | Nomm.n6 _ q r => DoneFit mine q ∧ DoneFit mine r
  | Nomm.n7 _ q => DoneFit mine q
  | Nomm.n11s tag q _ => hintStatic tag = true ∨ DoneFit mine q
  | Nomm.n11d tag _ q _ => hintDynamic tag = true ∨ DoneFit mine q
  | _ => True

/-- A function that returns one noun fits every formula. -/
theorem DoneFit.one : ∀ nm : Nomm, DoneFit Rets.one nm
  | Nomm.cons _ _ => trivial
  | Nomm.n0 _ => trivial
  | Nomm.n1 _ => trivial
  | Nomm.n2 _ _ _ => trivial
  | Nomm.n3 _ => rfl
  | Nomm.n4 _ => rfl
  | Nomm.n5 _ _ => rfl
  | Nomm.n6 _ q r => ⟨DoneFit.one q, DoneFit.one r⟩
  | Nomm.n7 _ q => DoneFit.one q
  | Nomm.n10 _ _ _ => trivial
  | Nomm.n11s _ q _ => Or.inr (DoneFit.one q)
  | Nomm.n11d _ _ q _ => Or.inr (DoneFit.one q)
  | Nomm.mean _ _ _ _ _ => trivial
  | Nomm.n12 _ _ => trivial

section Leaf

variable (env : CallEnv)
  (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
    Option (Bell × Option Noun × SiteK) → CGoalL LS → List Nat → CM TM (NextL LS))
  (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (region : List Nat)

/-- `[%1 k]` toward a goal with no need: the empty need, and the jump to a new block or one of the two jumps of
the goal `%pick`. -/
theorem runLCX_n1_th (k : Noun) (goal : CGoalL LS) (g : Gen TM) (hg : ∀ laz th, goal ≠ CGoalL.next laz th)
    (hm : hintMine env hint = Rets.one) :
    Ret (runLCX env call hint (Nomm.n1 k) goal region) g
      (fun r g' => KeepsR g g' ∧ r.laz = ofSure Sure.bunt ∧
        (ThNew g g' r.th ∨ ∃ z o, goal = CGoalL.pick z o ∧ (r.th = z ∨ r.th = o))) := by
  simp only [runLCX]
  cases goal with
  | done =>
    simp only [hm]
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retT _ _ (FinB.leaf rfl rfl)) fun o g2 h2 => ?_
    obtain ⟨k2, ho, hb, -, hbo⟩ := h2
    have ho' : o = g.bo := ho
    subst ho'
    have hbo' : g2.bo = g.bo + 1 := hbo
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans k2, rfl, Or.inl ⟨rfl, hb, by omega⟩⟩
  | pick z o =>
    show Ret (if k = A 0 then _ else if k = A 1 then _ else _) g _
    split
    · exact Ret.pure ⟨KeepsR.refl g, rfl, Or.inr ⟨z, o, rfl, Or.inl rfl⟩⟩
    · split
      · exact Ret.pure ⟨KeepsR.refl g, rfl, Or.inr ⟨z, o, rfl, Or.inr rfl⟩⟩
      · exact (bombL_th _ g (fun _ e => by cases e)).mono fun r g' h => ⟨h.1, h.2.1, Or.inl h.2.2⟩
  | next laz th => exact absurd rfl (hg laz th)

end Leaf

/-- What a case of `+run` leaves.  `originW` (every entry of the need handed back is at a new label, or has the label
and the way of an entry of the goal) and `regOrigin` (every register of the need handed back is new or a register of
the goal). -/
structure RunPost (s : GenSf TM) (goal : CGoalL LS) (r : NextL LS) (s' : GenSf TM) : Prop where
  keeps : KeepsF s s'
  fresh : Fresh s'
  need : GoalOK s' r.laz
  retire : Retire s s' (goalEnts goal)
  origin : Origin s s' (goalEnts goal) r.laz.ents
  originW : OriginW s.g.bo (goalEnts goal) r.laz.ents
  regOrigin : ∀ x ∈ lazRegs r.laz, s.g.re ≤ x ∨ x ∈ goalRegs goal
  th : ThOK s' r.th

/-- (HINTED), the static hypothesis: `+hinted` is defined at the formula and at every formula inside it (`+past` asks
it of each formula that `+run` is called on; `orB` does not look at its second argument after a `&`, so the clause is
said of every sub-formula).  It follows from the closedness of the code table (A3): `+hinted` crashes only at
`pure:(~(got by cod) b)` of a direct callee. -/
def Hinted (cod : Bell → Option Bool) : Nomm → Prop
  | Nomm.cons p q => (∃ b, hinted cod (Nomm.cons p q) = some b) ∧ Hinted cod p ∧ Hinted cod q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q info => (∃ b, hinted cod (Nomm.n2 p q info) = some b) ∧ Hinted cod p ∧ Hinted cod q
  | Nomm.n3 p => Hinted cod p
  | Nomm.n4 p => Hinted cod p
  | Nomm.n5 p q => (∃ b, hinted cod (Nomm.n5 p q) = some b) ∧ Hinted cod p ∧ Hinted cod q
  | Nomm.n6 p q r => (∃ b, hinted cod (Nomm.n6 p q r) = some b) ∧ Hinted cod p ∧ Hinted cod q ∧ Hinted cod r
  | Nomm.n7 p q => (∃ b, hinted cod (Nomm.n7 p q) = some b) ∧ Hinted cod p ∧ Hinted cod q
  | Nomm.n10 a v q => (∃ b, hinted cod (Nomm.n10 a v q) = some b) ∧ Hinted cod v ∧ Hinted cod q
  | Nomm.n11s tag q body => (∃ b, hinted cod (Nomm.n11s tag q body) = some b) ∧ Hinted cod q
  | Nomm.n11d tag h q body => (∃ b, hinted cod (Nomm.n11d tag h q body) = some b) ∧ Hinted cod h ∧ Hinted cod q
  | Nomm.n12 p q => Hinted cod p ∧ Hinted cod q
  | Nomm.mean p _ q _ _ => Hinted cod p ∧ Hinted cod q

/-- `+hinted` is defined at a formula with (HINTED). -/
theorem Hinted.some {cod : Bell → Option Bool} : ∀ {nm : Nomm}, Hinted cod nm → ∃ b, hinted cod nm = Option.some b
  | Nomm.cons _ _, h => h.1
  | Nomm.n0 _, _ => ⟨false, rfl⟩
  | Nomm.n1 _, _ => ⟨false, rfl⟩
  | Nomm.n2 _ _ _, h => h.1
  | Nomm.n3 p, h => Hinted.some (nm := p) h
  | Nomm.n4 p, h => Hinted.some (nm := p) h
  | Nomm.n5 _ _, h => h.1
  | Nomm.n6 _ _ _, h => h.1
  | Nomm.n7 _ _, h => h.1
  | Nomm.n10 _ _ _, h => h.1
  | Nomm.n11s _ _ _, h => h.1
  | Nomm.n11d _ _ _ _, h => h.1
  | Nomm.n12 _ _, _ => ⟨true, rfl⟩
  | Nomm.mean _ _ _ _ _, _ => ⟨true, rfl⟩

open Lean Elab Tactic Meta in
/-- Unfold every matcher of the goal.  Two copies of one text have two families of matchers, and `rfl` does not
unfold a matcher at a variable; after this they are the same terms. -/
elab "delta_matchers" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let env ← getEnv
  let t' ← Core.transform t (pre := fun e => do
    if let .const n _ := e.getAppFn then
      if Lean.Meta.isMatcherCore env n then
        if let some e' ← delta? e then return .visit e'
    return .continue)
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- The type of a run: `$` of `+run` as a function of the nomm, the goal and the region. -/
abbrev RunFn := Nomm → CGoalL LS → List Nat → CMS TM (NextL LS)

/-- **One case of `+run` at mono `|` over a sub-run `R`**: the text of `runLCS2`
(`proofs/Model/Ska/SccLoopSoft2.lean`) with every call of `$` replaced by `R`.  `runLCS2_step` is the proof that it is
that text: `runLCS2 env snd` is `stepS env snd env.mine (layOfR env.rets)` of itself.  `mine` is `mine` of `+run`
(`(rets-mine mono)`: the shape of the function at mono `|`, `~` at mono `&`) and `lay` is `+lay-of` at that `mono`
(`layOfR env.rets` at mono `|`, `layOf` at mono `&`); the case `%2` reads `mine` through the environment
(`env.withMine mine`).  The case lemmas of this directory are stated of `stepS env snd mine lay R` under the
statement of the induction at `R` (`RunKeepsR`), so that they serve the run at mono `|` (`R := runLCS2 env snd`) and
the run at mono `&` (`R :=` the lifted `runLCHR`, `RetMono.lean`), whose cases are this text at `Rets.one` and
`layOf`, at a state where no label names a part. -/
def stepS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mine : Rets) (lay : Nomm → Lay → Option Lay) (R : RunFn) :
    RunFn
  | Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let nex ← liftS (doneNext mine)
            pure nex.goal
        | g => pure g : CMS TM (CGoalL LS))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← liftS (emit ⟨[], [], Termin.bom Option.none⟩)
          let nex2 ← R q (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← R p (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          copyLS nex1 nex2.laz
      | CGoalL.next laz th => do
          let (hed, tel, o) ← splitLS ⟨laz, th⟩
          let nexh ← liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region)
          let nex2 ← R q (CGoalL.next tel nexh.th) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← R p (CGoalL.next nexh.laz nex2.th) region
          copyLS nex1 nex2.laz
      | CGoalL.done => fun _ => Option.none
  | Nomm.n0 ax, goal, _ =>
      if ax = 0 then liftS (bombL (match goal with | CGoalL.next _ th => some th.there | _ => Option.none))
      else do
        let nex ← liftS (simpleNextM mine goal)
        if ax = 1 then pure nex else do
        let laz ← softFrom ax nex.laz
        match fromL ax laz with
        | some laz => pure ⟨laz, nex.th⟩
        | Option.none => fun _ => Option.none
  | Nomm.n1 k, goal, region =>
      match goal with
      | CGoalL.next laz th => do
          let o ← medeLS th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | CGoalL.done =>
          match mine with
          | Rets.one => liftS (runLC env (Nomm.n1 k) CGoalL.done region)
          | Rets.pair a b => do
              let nex ← liftS (doneNext (S := LS) (Rets.pair a b))
              let o ← medeLS nex.th k nex.laz
              pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | g => liftS (runLC env (Nomm.n1 k) g region)
  | Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then R p (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                let r' ← liftS re
                let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                R p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
          R p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done =>
          match mine with
          | Rets.one => do
              let (o0, o1) ← liftS doneBlocks
              let r ← liftS re
              let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
              R p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
          | Rets.pair _ _ => fun _ => Option.none
  | Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done =>
          match mine with
          | Rets.one => do
              let pro ← liftS re
              let arg ← liftS re
              let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
              R p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
          | Rets.pair _ _ => fun _ => Option.none
      | CGoalL.pick z o => do
          let pro ← liftS re
          let arg ← liftS re
          let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
          R p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomLS ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← liftS re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS TM (Nat × Nat))
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
          R p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | Nomm.n5 p q, goal, region => do
      let rp ← liftS re
      let rq ← liftS re
      let o ← (match goal with
        | CGoalL.pick z o => liftS (emit ⟨[], [], Termin.eqq rp rq z o⟩)
        | CGoalL.done =>
            match mine with
            | Rets.one => do
                let (o0, o1) ← liftS doneBlocks
                liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩)
            | Rets.pair _ _ => fun _ => Option.none
        | CGoalL.next laz th => do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then liftS (emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩)
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩) : CMS TM Nat)
      let nexq ← R q (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← liftS (pastL env.cod nexq p region)
      let nexp ← R p (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyLS nexp nexq.laz
  | Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => sixNextLCS (R p) (R q)
          (R r) q r laz th region lay
      | _ => do
          let nex1 ← R r goal region
          let nex0 ← R q goal region
          let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
          let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
          liftS (setTag yes region)
          liftS (setTag nuh region)
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy : Lazy LS := ⟨Sure.bunt, Lazy.side yes true yes nex0.laz ++ Lazy.side yes false nuh nex1.laz⟩
          let nexCond ← R p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          copyLS nexCond lazy
  | Nomm.n7 p q, goal, region => do
      let nex ← R q goal region
      R p nex.goal region
  | Nomm.n10 a v q, goal, region => do
      let next ← liftS (simpleNextM mine goal)
      let (don, rec, o) ← intoLS next a
      let nexR ← liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region)
      let nexDon ← R v (CGoalL.next don nexR.th) region
      let nexDon ← liftS (pastL env.cod nexDon q region)
      let nexRec ← R q (CGoalL.next nexR.laz nexDon.th) region
      copyLS nexRec nexDon.laz
  | Nomm.n2 p q info, goal, region =>
      callLS (env.withMine mine) (R p) (R q) p q info goal region
  | Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then R q goal region else do
      let nex ← liftS (simpleNextM mine goal)
      let nex ← liftS (pastIfL snd nex q region)
      let epil ← liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
      let nexFol ← R q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← liftS (lazyBound nexFol region)
      let prol ← liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
      pure ⟨nexFol.laz, jmp0 prol⟩
  | Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← R q goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← liftS (pastL env.cod nexFol h region)
        let nexToke ← R h (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        copyLS nexToke nexFol.laz
      else do
      let nex ← liftS (simpleNextM mine goal)
      let nex ← liftS (pastIfL snd nex q region)
      let toke ← liftS (re)
      let epil ← liftS (emit ⟨[], [match traceTag? tag with | some _ => Pole.hte | Option.none => Pole.hde tag toke body], Termin.hop nex.th⟩)
      let nexFol1 ← R q (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← liftS (lazyBound nexFol1 region)
      let prol ← liftS (emit ⟨[], [match traceTag? tag with | some t => Pole.htp t toke body | Option.none => Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
      let nexToke ← R h (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      copyLS nexToke nexFol2.laz
  | Nomm.mean p b q body k, goal, region =>
      let konst := meanKonst env b
      match (match konst with | some _ => some NeedOrd.none | Option.none => env.need b) with
      | Option.none => fun _ => Option.none
      | some bNed => do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let subV := flattenNeed subNed
          let nex ← liftS (simpleNextM mine goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [Pole.hte], Termin.hop nex.th⟩)
          let nexFol1 ← R q (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
          let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
          let nexArg ← (if snd p bNed then pure nexArg0 else do
            softNew prol 2 b Option.none subNed NeedOrd.none [] Rets.one nexFol2.th.there (some body)
            softBond nexArg0 region : CMS TM (NextL LS))
          let nexTrap ← R p (CGoalL.next nexArg.laz nexArg.th) region
          copyLS nexTrap nexFol2.laz
  | Nomm.n12 p q, goal, region => do
      let nex ← liftS (simpleNextM mine goal)
      let (out, pro) ← kerfS nex
      let rPath ← liftS (re)
      let rRef ← liftS (re)
      let oSpy ← liftS (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
      let nexPath ← R q (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← liftS (pastL env.cod nexPath p region)
      let nexRef ← R p (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      copyLS nexRef nexPath.laz

/-- **`runLCS2` is `stepS` of itself**: the text of `stepS` is the text of the model. -/
theorem runLCS2_step (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) :
    runLCS2 env snd nm goal region =
      stepS env snd env.mine (layOfR env.rets) (runLCS2 env snd) nm goal region := by
  cases nm <;> simp only [runLCS2, stepS] <;> delta_matchers <;> rfl

/-- **The statement of the induction for one nomm, over a run `R`**: under (HINTED) the run `R` returns at the nomm
and keeps the clauses.  At the goal `%done` the nomm fits the shape `mine` of the function (`DoneFit`).  At mono `|`
the run is `runLCS2 env snd` and `mine` is `env.mine` (`RunKeeps`); at mono `&` it is the lifted `runLCHR` on the
states where no label names a part, and `mine` is `~` (`RetMono.lean`). -/
def RunKeepsR (env : CallEnv) (mine : Rets) (R : RunFn) (nm : Nomm) : Prop :=
  Hinted env.cod nm → ∀ (goal : CGoalL LS) (region : List Nat) (s : GenSf TM), Fresh s →
    GoalPre s goal → (goal = CGoalL.done → DoneFit mine nm) → Ret (R nm goal region) s (RunPost s goal)

/-! ## The clause `entry` of a run -/

/-- The blocks a goal jumps to. -/
def goalTh : CGoalL LS → List Nat
  | CGoalL.next _ th => [th.there]
  | CGoalL.pick z o => [z.there, o.there]
  | CGoalL.done => []

/-- **(ENT), the clause `entry` of a run**: the block handed back is new or a block the goal jumps to; and if it is new, or was no
target (no terminator jumped to it, no `%bom` named it), it is no target behind the run. -/
def EntG (s : GenSf TM) (goal : CGoalL LS) (r : NextL LS) (s' : GenSf TM) : Prop :=
  (s.g.bo ≤ r.th.there ∨ r.th.there ∈ goalTh goal) ∧
    ((s.g.bo ≤ r.th.there ∨ ¬ Tgt s.g.blocks r.th.there) → ¬ Tgt s'.g.blocks r.th.there)

/-- A new block that is no target. -/
theorem EntG.new {s s' : GenSf TM} {goal : CGoalL LS} {r : NextL LS} (hle : s.g.bo ≤ r.th.there)
    (hh : ¬ Tgt s'.g.blocks r.th.there) : EntG s goal r s' := ⟨Or.inl hle, fun _ => hh⟩

/-- (ENT) of a case that hands back a block it has made: the block is new and no target. -/
def EntN (s : GenSf TM) (r : NextL LS) (s' : GenSf TM) : Prop :=
  s.g.bo ≤ r.th.there ∧ ¬ Tgt s'.g.blocks r.th.there

theorem EntN.mono {s0 s s' : GenSf TM} {r : NextL LS} (h : EntN s r s') (hbo : s0.g.bo ≤ s.g.bo) : EntN s0 r s' :=
  ⟨Nat.le_trans hbo h.1, h.2⟩

theorem EntN.ent {s s' : GenSf TM} {goal : CGoalL LS} {r : NextL LS} (h : EntN s r s') : EntG s goal r s' :=
  EntG.new h.1 h.2

/-- **Two steps in a row**: (ENT) of the second toward the goal `goal'`, seen from before the first, when a
block that `goal'` jumps to is new or a block of the goal, and is no target behind the first step if it is new
or was none. -/
theorem EntG.seq {s s1 s' : GenSf TM} {goal goal' : CGoalL LS} {r : NextL LS} (E : EntG s1 goal' r s')
    (hbo : s.g.bo ≤ s1.g.bo) (hgo : ∀ t ∈ goalTh goal', s.g.bo ≤ t ∨ t ∈ goalTh goal)
    (hgh : ∀ t ∈ goalTh goal', (s.g.bo ≤ t ∨ ¬ Tgt s.g.blocks t) → ¬ Tgt s1.g.blocks t) :
    EntG s goal r s' := by
  obtain ⟨o1, h1⟩ := E
  refine ⟨?_, fun hyp => h1 ?_⟩
  · rcases o1 with lo | hm
    · exact Or.inl (Nat.le_trans hbo lo)
    · exact hgo _ hm
  · rcases o1 with lo | hm
    · exact Or.inl lo
    · exact Or.inr (hgh _ hm hyp)

/-- The statement of the induction with (ENT). -/
def RunKeepsE (env : CallEnv) (mine : Rets) (R : RunFn) (nm : Nomm) : Prop :=
  Hinted env.cod nm → ∀ (goal : CGoalL LS) (region : List Nat) (s : GenSf TM), Fresh s →
    GoalPre s goal → (goal = CGoalL.done → DoneFit mine nm) →
    Ret (R nm goal region) s (fun r s' => RunPost s goal r s' ∧ EntG s goal r s')

theorem RunKeepsE.toR {env : CallEnv} {mine : Rets} {R : RunFn} {nm : Nomm} (h : RunKeepsE env mine R nm) :
    RunKeepsR env mine R nm :=
  fun hh goal region s hf h0 hd => (h hh goal region s hf h0 hd).mono fun _ _ p => p.1

/-- What a case lemma with (ENT) proves. -/
abbrev StepKeepsE (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mine : Rets) (lay : Nomm → Lay → Option Lay)
    (R : RunFn) (nm : Nomm) : Prop :=
  RunKeepsE env mine (stepS env snd mine lay R) nm

/-- **The statement of the induction for one nomm** at mono `|`: `RunKeepsR` at the run `runLCS2 env snd` and the
shape `env.mine`. -/
def RunKeeps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  RunKeepsR env env.mine (runLCS2 env snd) nm

/-- **What a case lemma proves**: the text of the case over the sub-run `R` returns and keeps the clauses. -/
abbrev StepKeeps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mine : Rets) (lay : Nomm → Lay → Option Lay)
    (R : RunFn) (nm : Nomm) : Prop :=
  RunKeepsR env mine (stepS env snd mine lay R) nm

/-- A case lemma at the run of mono `|` is the statement of the induction there. -/
theorem StepKeeps.run {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (h : StepKeeps env snd env.mine (layOfR env.rets) (runLCS2 env snd) nm) : RunKeeps env snd nm := by
  intro hh goal region s hf h0 hd
  rw [runLCS2_step]
  exact h hh goal region s hf h0 hd

/-- `Ret` reads the run at the one state. -/
theorem Ret.congrS {σ α : Type} {m m' : StateT σ Option α} {s : σ} {Q : α → σ → Prop} (e : m s = m' s)
    (h : Ret m' s Q) : Ret m s Q := by
  obtain ⟨a, s', hm, hq⟩ := h
  exact ⟨a, s', e.trans hm, hq⟩

/-! ## A need that waits -/

/-- The clauses of a need survive a step with the frame `KeepsF` that retires none of its soft labels. -/
theorem GoalOK.keepF {s s' : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) (k : KeepsF s s')
    (hsur : ∀ e ∈ laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → HoonMap.get s'.sofp e.o = some p) :
    GoalOK s' laz := by
  have back : ∀ e ∈ laz.ents, ∀ p, HoonMap.get s'.sofp e.o = some p → HoonMap.get s.sofp e.o = some p :=
    fun e he p hp => k.sofp e.o (h.old e he) p hp
  have noneT : ∀ e ∈ laz.ents, HoonMap.get s'.sofp e.o = none → HoonMap.get s.sofp e.o = none :=
    fun e he hn => by
      cases hg : HoonMap.get s.sofp e.o with
      | none => rfl
      | some p => rw [hsur e he p hg] at hn; cases hn
  refine ⟨h.look, h.regs.le k.g.re, ⟨fun e he => ?_, ?_⟩,
    fun e he => Nat.lt_of_lt_of_le (h.old e he) k.g.keep.bo, fun e he => ?_, h.tidy⟩
  · have G := h.ents.1 e he
    refine ⟨G.look, G.regs.le k.g.re,
      ⟨fun hn => (G.loop.plain (noneT e he hn)).keep k.g.keep, fun sp hsp => ?_⟩, fun sp hsp => ?_⟩
    · obtain ⟨c, hc, hb, hp⟩ := G.loop.soft sp (back e he sp hsp)
      obtain ⟨c', hc', eh⟩ := k.soft.1 _ c hc
      exact ⟨c', hc', by rw [eh]; exact hb.keep k.g.keep, hp⟩
    · obtain ⟨a, b, c⟩ := G.soft sp (back e he sp hsp)
      exact ⟨a, b, c.keep k.g.keep⟩
  · refine List.Pairwise.imp_of_mem (fun {a b} ha _ hab eq => ?_) h.ents.2
    have hn := hab eq
    cases hg : HoonMap.get s'.sofp a.o with
    | none => rfl
    | some p => rw [back a ha p hg] at hn; cases hn
  · exact ⟨fun hn => ((h.tag e he).1 (noneT e he hn)).keep k.g.keep,
      fun p hp => ((h.tag e he).2 p (back e he p hp)).keep k.g.keep⟩

/-- **A need that waits keeps its clauses** across a step that retires only labels of `gs`, when it shares no
soft label with `gs`. -/
theorem GoalOK.across {s s' : GenSf TM} {laz : Lazy LS} {gs : List (LazyEnt LS)} (h : GoalOK s laz)
    (k : KeepsF s s') (hr : Retire s s' gs) (ha : SoftApart s laz.ents gs) : GoalOK s' laz :=
  h.keepF k fun e he p hp => (hr e.o p hp).resolve_right fun ⟨g, hg, eq⟩ => by
    have hn := ha e he g hg eq.symm
    rw [hp] at hn; cases hn

/-- A need that waits shares no soft label with the need that the step hands back. -/
theorem SoftApart.post {s s' : GenSf TM} {es gs rs : List (LazyEnt LS)} (ha : SoftApart s es gs)
    (hold : ∀ e ∈ es, e.o < s.g.bo) (k : KeepsF s s') (ho : Origin s s' gs rs) : SoftApart s' es rs := by
  intro e he r hr eq
  cases hg : HoonMap.get s'.sofp e.o with
  | none => rfl
  | some p =>
    exfalso
    rcases ho r hr ⟨p, by rw [← eq]; exact hg⟩ with hb | ⟨g, hgm, ego⟩
    · have := hold e he; omega
    · have hn := ha e he g hgm (eq.trans ego.symm)
      rw [k.sofp e.o (hold e he) p hg] at hn; cases hn

/-- The registers of a need with `GoalOK` are below `re-gen`. -/
theorem GoalOK.regsLt {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) : ∀ x ∈ lazRegs laz, x < s.g.re := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h.regs.2 x hx
  · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.1 hx
    exact (h.ents.1 e he).regs.2 x hxe

/-- **A need that waits stays apart** from the need that the step hands back: one way at one label ((WAY)), no
register in common. -/
theorem ApartT.post {s : GenSf TM} {w g r : Lazy LS} (ha : ApartT w g) (hw : GoalOK s w)
    (ho : OriginW s.g.bo g.ents r.ents) (hr : ∀ x ∈ lazRegs r, s.g.re ≤ x ∨ x ∈ lazRegs g) : ApartT w r := by
  refine ⟨fun e he x hx eq => ?_, fun x hx hx' => ?_⟩
  · rcases ho x hx with lo | ⟨y, hy, eo, ew⟩
    · have := hw.old e he; omega
    · exact (ha.way e he y hy (eq.trans eo.symm)).trans ew
  · rcases hr x hx' with lo | hg
    · have := hw.regsLt x hx; omega
    · exact ha.regs x hx hg

/-! ## `+mede` with the labels it retires -/

/-- The walk of `+mede` over the entries: only the labels of the entries change in `sofp.gen`. -/
theorem walkEntsMede_sharp (som : Noun) : ∀ (es : List (LazyEnt LS)) (s : GenSf TM), EntsOK s es →
    Ret (walkEntsS (medeGateS som) es : CMS TM Unit) s (fun _ s' => KeepsM s s' ∧
      ∀ l, (∀ e ∈ es, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) := by
  intro es
  induction es with
  | nil => intro s _; exact Ret.pure ⟨KeepsM.refl s, fun _ _ => rfl⟩
  | cons e rest ih =>
    intro s h
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 h.2
    refine Ret.bind (medeGateS_ret (h.1 e List.mem_cons_self) som) fun _ s1 h1 => ?_
    obtain ⟨k1, hsame⟩ := h1
    have hrest : EntsOK s rest := ⟨fun e2 he2 => h.1 e2 (List.mem_cons_of_mem _ he2), hp2⟩
    have hrest1 : EntsOK s1 rest := hrest.keep k1 fun e2 he2 hn => by
      by_cases heq : e2.o = e.o
      · rw [heq]; exact hp1 e2 he2 heq.symm
      · rw [hsame _ heq] at hn; exact hn
    exact (ih s1 hrest1).mono fun _ s2 ⟨k2, h2⟩ => ⟨k1.trans k2, fun l hl => by
      rw [h2 l (fun e2 he2 => hl e2 (List.mem_cons_of_mem _ he2)),
        hsame l (fun eq => hl e List.mem_cons_self eq.symm)]⟩

/-- **`+mede` at mono `|`, with the labels it retires**: only the labels of the entries of the need change in
`sofp.gen`. -/
theorem medeLS_sharp {laz : Lazy LS} {s : GenSf TM} (h0 : Look0 laz.sure) (hreg : NeedOK s.g.re laz.sure.ned)
    (hfresh : HoonMap.get s.sofp s.g.bo = none) (hents : EntsOK s laz.ents) (th : Jmp) (som : Noun)
    (hth : FinB s.g ⟨[], [], Termin.hop th⟩) :
    Ret (medeLS th som laz : CMS TM Nat) s (fun o s' => KeepsM s s' ∧ o = s.g.bo ∧
      (∀ l, (∀ e ∈ laz.ents, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      Blk s'.g s.g.bo ∧ s.g.bo < s'.g.bo) := by
  unfold medeLS
  refine Ret.bind (Ret.liftS (emit_retT _ s.g hth)) fun o s1 h1 => ?_
  obtain ⟨⟨k1, rfl, hbo, hre, hbo1⟩, hsoft, hsofp⟩ := h1
  have hbo1' : s1.g.bo = s.g.bo + 1 := hbo1
  have kl1 : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
  refine Ret.bind (P := fun ss s' => s1 = ss ∧ s1 = s') ⟨s1, s1, rfl, rfl, rfl⟩ fun ss s2 h => ?_
  obtain ⟨rfl, rfl⟩ := h
  split
  · exact Ret.pure ⟨kl1.keepsM, rfl, fun l _ => by rw [hsofp], hbo, by omega⟩
  · have hf1 : HoonMap.get s1.sofp s.g.bo = none := by rw [hsofp]; exact hfresh
    have hgate : GateOK s1 s.g.bo laz.sure :=
      ⟨h0, by rw [hre]; exact hreg, ⟨fun _ => hbo, fun sp hs => by rw [hf1] at hs; cases hs⟩,
        fun sp hs => by rw [hf1] at hs; cases hs⟩
    have hw : Ret (walkLazyS (medeGateS som) s.g.bo laz : CMS TM Unit) s1 (fun _ s' => KeepsM s1 s' ∧
        ∀ l, (∀ e ∈ laz.ents, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s1.sofp l) := by
      unfold walkLazyS
      refine Ret.bind (medeGateS_ret hgate som) fun _ s2 h2 => ?_
      obtain ⟨k2, hsame⟩ := h2
      have he2 : EntsOK s2 laz.ents := hents.keep (kl1.keepsM.trans k2) fun e _ hn => by
        by_cases heq : e.o = s.g.bo
        · rw [heq]; exact hfresh
        · rw [hsame _ heq, hsofp] at hn; exact hn
      exact (walkEntsMede_sharp som laz.ents s2 he2).mono fun _ s3 ⟨k3, h3⟩ => ⟨k2.trans k3, fun l hl => by
        rw [h3 l hl]
        by_cases hb : l = s.g.bo
        · rw [hb, k2.none hf1, hf1]
        · exact hsame l hb⟩
    exact Ret.bind hw fun _ s3 ⟨k3, h3⟩ => Ret.pure ⟨kl1.keepsM.trans k3, rfl, (fun l hl => by
      rw [h3 l hl, hsofp]), hbo.keep k3.g.keep, by have := k3.g.keep.bo; omega⟩

/-! ## The leaf cases -/

/-- A step that leaves `sofp.gen` as it is and hands back a need with no entry. -/
theorem RunPost.of_lift {s s' : GenSf TM} {goal : CGoalL LS} {r : NextL LS} (hf : Fresh s) (k : KeepsL s s')
    (hg : GoalOK s' r.laz) (he : r.laz.ents = []) (hr : lazRegs r.laz = []) (ht : ThOK s' r.th) :
    RunPost s goal r s' :=
  ⟨k.keepsM.keepsF, hf.keepM k.keepsM, hg, fun l p hp => Or.inl (by rw [k.sofp]; exact hp),
    fun e' he' _ => (by rw [he] at he'; cases he'), fun e' he' => (by rw [he] at he'; cases he'),
    fun x hx => (by rw [hr] at hx; cases hx), ht⟩

/-- **`[%1 k]`**: the case returns and keeps the clauses. -/
theorem runKeeps_n1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mine : Rets) (lay : Nomm → Lay → Option Lay)
    (R : RunFn) (k : Noun) : StepKeeps env snd mine lay R (Nomm.n1 k) := by
  intro _ goal region s hf h0 _
  simp only [stepS]
  cases goal with
  | next laz th =>
    have h : GoalOK s laz := h0.1
    refine Ret.bind (medeLS_sharp h.look h.regs (hf _ (Nat.le_refl _)).1 h.ents th k h0.2.hop) fun o s' h' => ?_
    obtain ⟨km, rfl, hsame, hb, hlt⟩ := h'
    refine Ret.pure ⟨km.keepsF, hf.keepM km, GoalOK.bunt s', fun l p hp => ?_, fun e' he' _ => (by cases he'),
      fun e' he' => (by cases he'), fun x hx => (by rw [lazRegs_bunt] at hx; cases hx),
      ⟨rfl, hb, km.none (hf _ (Nat.le_refl _)).1, hlt⟩⟩
    by_cases hl : ∃ e ∈ laz.ents, e.o = l
    · exact Or.inr hl
    · exact Or.inl (by rw [hsame l (fun e he eq => hl ⟨e, he, eq⟩)]; exact hp)
  | done =>
    cases mine with
    | one =>
      refine (Ret.liftS (runLCX_n1_th env _ _ region k CGoalL.done s.g (fun _ _ e => by cases e) rfl)).mono
        fun r s' h => ?_
      obtain ⟨⟨kR, hl, hth⟩, hsoft, hsofp⟩ := h
      have kl : KeepsL s s' := ⟨kR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
      refine RunPost.of_lift hf kl (by rw [hl]; exact GoalOK.bunt s') (by rw [hl]; rfl)
        (by rw [hl]; exact lazRegs_bunt) ?_
      rcases hth with hn | ⟨z, o, eg, _⟩
      · exact hn.ok hf kl
      · cases eg
    | pair a b =>
      -- `+done-next`, then the constant against the need of the parts
      refine Ret.bind (Ret.liftS (doneNext_retT (Rets.pair a b) s.g)) fun nex s1 h => ?_
      obtain ⟨⟨k1, ned, rfl, hp, hn, hr, hb, hbo⟩, hsoft, hsofp⟩ := h
      have kl : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
      have hf1 : Fresh s1 := hf.keepM kl.keepsM
      have hbo' : s1.g.bo = s.g.bo + 1 := hbo
      have hg1 : GoalOK s1 (ofSure ⟨ned, HoonSet.empty⟩) := GoalOK.ned hp hn (fun r h => (hr r h).2)
      have ht1 : ThOK s1 (jmp0 s.g.bo) := ThOK.fresh hf kl hb (by omega)
      refine Ret.bind (medeLS_sharp hg1.look hg1.regs (hf1 _ (Nat.le_refl _)).1 hg1.ents (jmp0 s.g.bo) k ht1.hop)
        fun o s' h' => ?_
      obtain ⟨km, rfl, hsame, hb', hlt⟩ := h'
      refine Ret.pure ⟨kl.keepsM.keepsF.trans km.keepsF, hf1.keepM km, GoalOK.bunt s', fun l p hp' => ?_,
        fun e' he' _ => (by cases he'), fun e' he' => (by cases he'),
        fun x hx => (by rw [lazRegs_bunt] at hx; cases hx),
        ⟨rfl, hb', km.none (hf1 _ (Nat.le_refl _)).1, hlt⟩⟩
      exact Or.inl (by rw [hsame l (fun e he _ => by cases he), hsofp]; exact hp')
  | pick z o =>
    refine (Ret.liftS (runLCX_n1_th env _ _ region k (CGoalL.pick z o) s.g
      (fun _ _ e => by cases e) rfl)).mono fun r s' h => ?_
    obtain ⟨⟨kR, hl, hth⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s' := ⟨kR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
    refine RunPost.of_lift hf kl (by rw [hl]; exact GoalOK.bunt s') (by rw [hl]; rfl)
      (by rw [hl]; exact lazRegs_bunt) ?_
    rcases hth with hn | ⟨z', o', eg, hzo⟩
    · exact hn.ok hf kl
    · cases eg
      rcases hzo with e | e
      · rw [e]; exact ThOK.keepF h0.1 kl.keepsM.keepsF
      · rw [e]; exact ThOK.keepF h0.2 kl.keepsM.keepsF

/-- **`[%0 ax]`**: the case returns and keeps the clauses, at every axis. -/
theorem runKeeps_n0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mine : Rets) (lay : Nomm → Lay → Option Lay)
    (R : RunFn) (ax : Nat) : StepKeeps env snd mine lay R (Nomm.n0 ax) := by
  intro _ goal region s hf h0 _
  have hgb : GoalB s.g goal := h0.goalB
  simp only [stepS]
  split
  · refine (Ret.liftS (bombL_th _ s.g (by miss_blk goal hgb))).mono fun r s' h => ?_
    obtain ⟨⟨kR, hl, hth⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s' := ⟨kR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
    exact RunPost.of_lift hf kl (by rw [hl]; exact GoalOK.bunt s') (by rw [hl]; rfl)
      (by rw [hl]; exact lazRegs_bunt) (hth.ok hf kl)
  · refine Ret.bind (Ret.liftS (simpleNextM_retT mine goal s.g hgb)) fun nex s1 h => ?_
    obtain ⟨⟨k1, hc⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
    have hf1 : Fresh s1 := hf.keepM kl.keepsM
    have facts : (∀ e ∈ nex.laz.ents, e ∈ goalEnts goal) ∧
        (∀ x ∈ lazRegs nex.laz, s.g.re ≤ x ∨ x ∈ goalRegs goal) ∧ GoalOK s1 nex.laz ∧ ThOK s1 nex.th := by
      rcases hc with ⟨laz, th, rfl, rfl, eg⟩ | ⟨ned, rfl, hp, hn, hr, hb, hbo⟩
      · have es : s1 = s := by
          cases s1; cases s; simp only [GenSf.mk.injEq]; exact ⟨eg, hsoft, hsofp⟩
        rw [es]
        exact ⟨fun e he => he, fun x hx => Or.inr hx, h0.1, h0.2⟩
      · refine ⟨fun e he => (by cases he), fun x hx => ?_, GoalOK.ned hp hn (fun r h => (hr r h).2),
          ThOK.fresh hf kl hb (by omega)⟩
        have hx' : x ∈ lazRegs (ofSure ⟨ned, HoonSet.empty⟩ : Lazy LS) := hx
        rw [lazRegs_ned] at hx'
        exact Or.inl (hr x hx').1
    obtain ⟨hsub, hreg1, hg1, ht1⟩ := facts
    split
    · exact Ret.pure ⟨kl.keepsM.keepsF, hf1, hg1, fun l p hp => Or.inl (by rw [hsofp]; exact hp),
        fun e' he' _ => Or.inr ⟨e', hsub e' he', rfl⟩, fun e' he' => Or.inr ⟨e', hsub e' he', rfl, rfl⟩, hreg1,
        ht1⟩
    · refine Ret.bind (softFrom_fromL_keeps (ax := ax) (by omega) hf1 hg1)
        fun laz' s2 ⟨laz'', efr, kf, hf2, hg2, hlow, horig, horW, hregs⟩ => ?_
      rw [efr]
      refine Ret.pure ⟨kl.keepsM.keepsF.trans kf, hf2, hg2, fun l p hp => ?_, fun e'' he'' hsome => ?_,
        fun e'' he'' => ?_, fun x hx => hreg1 x (by rw [← hregs]; exact hx), ht1.keepF kf⟩
      rotate_left 2
      · rcases horW e'' he'' with lo | ⟨e, he, eq⟩
        · exact Or.inl (Nat.le_trans k1.keep.bo lo)
        · exact Or.inr ⟨e, hsub e he, eq⟩
      · have hl : l < s.g.bo := Nat.lt_of_not_le fun hle => by rw [(hf l hle).1] at hp; cases hp
        rcases hlow l (Nat.lt_of_lt_of_le hl k1.keep.bo) with h' | ⟨e, he, eo⟩
        · exact Or.inl (by rw [h', hsofp]; exact hp)
        · exact Or.inr ⟨e, hsub e he, eo⟩
      · exact Or.inl (Nat.le_trans k1.keep.bo (horig e'' he'' hsome))

/-- A case lemma with (ENT) at the run of mono `|`. -/
theorem StepKeepsE.run {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    (h : StepKeepsE env snd env.mine (layOfR env.rets) (runLCS2 env snd) nm) :
    RunKeepsE env env.mine (runLCS2 env snd) nm := by
  intro hh goal region s hf h0 hd
  rw [runLCS2_step]
  exact h hh goal region s hf h0 hd

/-- `+simple-next` of a function that returns in the shape `mine`, in `CMS`, with the clauses of what it hands
back. -/
theorem simpleNextMS_keeps (mine : Rets) {goal : CGoalL LS} {s : GenSf TM} (hf : Fresh s) (h0 : GoalPre s goal) :
    Ret (Comp.liftS (simpleNextM mine goal) : CMS TM (NextL LS)) s (fun nex s1 => KeepsL s s1 ∧
      GoalOK s1 nex.laz ∧ ThOK s1 nex.th ∧ (∀ e ∈ nex.laz.ents, e ∈ goalEnts goal) ∧
      ∀ x ∈ lazRegs nex.laz, s.g.re ≤ x ∨ x ∈ goalRegs goal) := by
  refine (Ret.liftS (simpleNextM_retT mine goal s.g h0.goalB)).mono fun nex s1 h => ?_
  obtain ⟨⟨k1, hc⟩, hsoft, hsofp⟩ := h
  have kl : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
  rcases hc with ⟨laz, th, rfl, rfl, eg⟩ | ⟨ned, rfl, hp, hn, hr, hb, hbo⟩
  · have es : s1 = s := by
      cases s1; cases s; simp only [GenSf.mk.injEq]; exact ⟨eg, hsoft, hsofp⟩
    rw [es]; exact ⟨KeepsL.refl s, h0.1, h0.2, fun e he => he, fun x hx => Or.inr hx⟩
  · have hbo' : s1.g.bo = s.g.bo + 1 := hbo
    refine ⟨kl, GoalOK.ned hp hn (fun r h => (hr r h).2), ThOK.fresh hf kl hb (by omega),
      fun e he => (by cases he), fun x hx => ?_⟩
    have hx' : x ∈ lazRegs (ofSure ⟨ned, HoonSet.empty⟩ : Lazy LS) := hx
    rw [lazRegs_ned] at hx'
    exact Or.inl (hr x hx').1

end Formalization.SkaModel.Total
