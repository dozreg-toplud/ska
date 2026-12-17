import lemmas.Total.RetFrom

/-! # The statement of the induction on the nomm at mono `|`, and its leaf cases (track TOT, run three, 2026-12-17)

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

/-! ## (TH): the jumps of a goal

Rows `totThArgs`, `totThBlk`, `totThPlain`, `totThOld` (the jump of a goal `%next`), `totPick*` (the two jumps of
a goal `%pick`), `totTh*Post` (the jump handed back): runs T12, T13. -/

/-- `+emit`, with all it does to the counters. -/
theorem emit_retT (b : Blob) (g : Gen TM) :
    Ret (emit b : CM TM Nat) g (fun o g' => KeepsR g g' ∧ o = g.bo ∧ Blk g' o ∧ g'.re = g.re ∧
      g'.bo = g.bo + 1) := by
  refine ((emit_retR b g).of_law (Q := fun _ g' => g'.bo = g.bo + 1) fun o g' e => ?_).mono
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

/-- The jump to a block that has just been made. -/
theorem ThOK.fresh {s s' : GenSf TM} (hf : Fresh s) (k : KeepsL s s') (hb : Blk s'.g s.g.bo)
    (hlt : s.g.bo < s'.g.bo) : ThOK s' (jmp0 s.g.bo) :=
  ⟨rfl, hb, (by rw [k.sofp]; exact hf _ (Nat.le_refl _)), hlt⟩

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

/-- The jump handed back by a leaf goes to the block it has just made. -/
def ThNew (g g' : Gen TM) (th : Jmp) : Prop := th = jmp0 g.bo ∧ Blk g' g.bo ∧ g.bo < g'.bo

theorem ThNew.ok {s s' : GenSf TM} {th : Jmp} (h : ThNew s.g s'.g th) (hf : Fresh s) (k : KeepsL s s') :
    ThOK s' th := by
  obtain ⟨e, hb, hlt⟩ := h
  rw [e]; exact ThOK.fresh hf k hb hlt

theorem bombL_th (miss : Option Nat) (g : Gen TM) :
    Ret (bombL miss : CM TM (NextL LS)) g (fun r g' => KeepsR g g' ∧ r.laz = ofSure Sure.bunt ∧
      ThNew g g' r.th) := by
  refine Ret.bind (emit_retT _ g) fun o g2 h2 => ?_
  obtain ⟨k2, ho, hb, -, hbo⟩ := h2
  subst ho
  exact Ret.pure ⟨k2, rfl, rfl, hb, by omega⟩

/-- `+simple-next` with the jump: the goal's own, from the same state, or to a new block. -/
theorem simpleNextL_retT (goal : CGoalL LS) (g : Gen TM) :
    Ret (simpleNextL goal : CM TM (NextL LS)) g (fun nex g' => KeepsR g g' ∧
      ((∃ laz th, goal = CGoalL.next laz th ∧ nex = ⟨laz, th⟩ ∧ g' = g) ∨
        ∃ r, nex = ⟨ofSure (lazyReg r), jmp0 g.bo⟩ ∧ r < g'.re ∧ g.re ≤ r ∧ Blk g' g.bo ∧
          g'.bo = g.bo + 1)) := by
  cases goal with
  | next laz th => exact Ret.pure ⟨KeepsR.refl g, Or.inl ⟨laz, th, rfl, rfl, rfl⟩⟩
  | done =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retT _ _) fun o g2 h2 => ?_
    obtain ⟨k2, ho, hb, hre, hbo⟩ := h2
    have ho' : o = g.bo := ho
    subst ho'
    have hre' : g2.re = g.re + 1 := hre
    have hbo' : g2.bo = g.bo + 1 := hbo
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans k2, Or.inr ⟨g.re, rfl, by omega, Nat.le_refl _, hb, hbo'⟩⟩
  | pick z o =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retT _ _) fun o' g2 h2 => ?_
    obtain ⟨k2, ho, hb, hre, hbo⟩ := h2
    have ho' : o' = g.bo := ho
    subst ho'
    have hre' : g2.re = g.re + 1 := hre
    have hbo' : g2.bo = g.bo + 1 := hbo
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans k2, Or.inr ⟨g.re, rfl, by omega, Nat.le_refl _, hb, hbo'⟩⟩

section Leaf

variable (env : CallEnv)
  (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
    Option (Bell × Option Noun) → Option Nomm → CGoalL LS → List Nat → CM TM (NextL LS))
  (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (sup : Option Nomm) (region : List Nat)

/-- `[%1 k]` toward a goal with no need: the empty need, and the jump to a new block or one of the two jumps of
the goal `%pick`. -/
theorem runLCX_n1_th (k : Noun) (goal : CGoalL LS) (g : Gen TM) (hg : ∀ laz th, goal ≠ CGoalL.next laz th) :
    Ret (runLCX env call hint sup (Nomm.n1 k) goal region) g
      (fun r g' => KeepsR g g' ∧ r.laz = ofSure Sure.bunt ∧
        (ThNew g g' r.th ∨ ∃ z o, goal = CGoalL.pick z o ∧ (r.th = z ∨ r.th = o))) := by
  simp only [runLCX]
  cases goal with
  | done =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retT _ _) fun o g2 h2 => ?_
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
      · exact (bombL_th _ g).mono fun r g' h => ⟨h.1, h.2.1, Or.inl h.2.2⟩
  | next laz th => exact absurd rfl (hg laz th)

end Leaf

/-- What a case of `+run` leaves.  Run four: `originW` (every entry of the need handed back is at a new label, or
has the label and the way of an entry of the goal: rows `totOriginW`, run T11) and `regOrigin` (every register of
the need handed back is new or a register of the goal: `totRegOrigin`, run T8). -/
structure RunPost (s : GenSf TM) (goal : CGoalL LS) (r : NextL LS) (s' : GenSf TM) : Prop where
  keeps : KeepsF s s'
  fresh : Fresh s'
  need : GoalOK s' r.laz
  retire : Retire s s' (goalEnts goal)
  origin : Origin s s' (goalEnts goal) r.laz.ents
  originW : OriginW s.g.bo (goalEnts goal) r.laz.ents
  regOrigin : ∀ x ∈ lazRegs r.laz, s.g.re ≤ x ∨ x ∈ goalRegs goal
  th : ThOK s' r.th

/-- (HINTED), the static hypothesis: `+hinted` is defined at the formula and at every formula inside it (`+past`
asks it of each formula that `+run` is called on; `orB` does not look at its second argument after a `&`, so
the clause is said of every sub-formula).  Row `totHinted` (run T8): 87,933 of 87,933 sub-runs in each mode.
It follows from the closedness of the code table (A3): `+hinted` crashes only at `pure:(~(got by cod) b)` of a
direct callee. -/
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

/-- **The statement of the induction for one nomm**: under (HINTED) the case returns and keeps the clauses. -/
def RunKeeps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) : Prop :=
  Hinted env.cod nm → ∀ (sup : Option Nomm) (goal : CGoalL LS) (region : List Nat) (s : GenSf TM), Fresh s →
    GoalPre s goal → Ret (runLCS2 env snd sup nm goal region) s (RunPost s goal)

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
      obtain ⟨c', hc', eh⟩ := k.soft _ c hc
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
    (hfresh : HoonMap.get s.sofp s.g.bo = none) (hents : EntsOK s laz.ents) (th : Jmp) (som : Noun) :
    Ret (medeLS th som laz : CMS TM Nat) s (fun o s' => KeepsM s s' ∧ o = s.g.bo ∧
      (∀ l, (∀ e ∈ laz.ents, e.o ≠ l) → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      Blk s'.g s.g.bo ∧ s.g.bo < s'.g.bo) := by
  unfold medeLS
  refine Ret.bind (Ret.liftS (emit_retT _ s.g)) fun o s1 h1 => ?_
  obtain ⟨⟨k1, rfl, hbo, hre, hbo1⟩, hsoft, hsofp⟩ := h1
  have hbo1' : s1.g.bo = s.g.bo + 1 := hbo1
  have kl1 : KeepsL s s1 := ⟨k1, hsofp, fun l c hc => ⟨c, by rw [hsoft]; exact hc, rfl⟩⟩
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
theorem runKeeps_n1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (k : Noun) : RunKeeps env snd (Nomm.n1 k) := by
  intro _ sup goal region s hf h0
  simp only [runLCS2]
  cases goal with
  | next laz th =>
    have h : GoalOK s laz := h0.1
    refine Ret.bind (medeLS_sharp h.look h.regs (hf _ (Nat.le_refl _)) h.ents th k) fun o s' h' => ?_
    obtain ⟨km, rfl, hsame, hb, hlt⟩ := h'
    refine Ret.pure ⟨km.keepsF, hf.keepM km, GoalOK.bunt s', fun l p hp => ?_, fun e' he' _ => (by cases he'),
      fun e' he' => (by cases he'), fun x hx => (by rw [lazRegs_bunt] at hx; cases hx),
      ⟨rfl, hb, km.none (hf _ (Nat.le_refl _)), hlt⟩⟩
    by_cases hl : ∃ e ∈ laz.ents, e.o = l
    · exact Or.inr hl
    · exact Or.inl (by rw [hsame l (fun e he eq => hl ⟨e, he, eq⟩)]; exact hp)
  | done =>
    refine (Ret.liftS (runLCX_n1_th env _ _ sup region k CGoalL.done s.g (fun _ _ e => by cases e))).mono
      fun r s' h => ?_
    obtain ⟨⟨kR, hl, hth⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s' := ⟨kR, hsofp, fun _ c hc => ⟨c, by rw [hsoft]; exact hc, rfl⟩⟩
    refine RunPost.of_lift hf kl (by rw [hl]; exact GoalOK.bunt s') (by rw [hl]; rfl)
      (by rw [hl]; exact lazRegs_bunt) ?_
    rcases hth with hn | ⟨z, o, eg, _⟩
    · exact hn.ok hf kl
    · cases eg
  | pick z o =>
    refine (Ret.liftS (runLCX_n1_th env _ _ sup region k (CGoalL.pick z o) s.g
      (fun _ _ e => by cases e))).mono fun r s' h => ?_
    obtain ⟨⟨kR, hl, hth⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s' := ⟨kR, hsofp, fun _ c hc => ⟨c, by rw [hsoft]; exact hc, rfl⟩⟩
    refine RunPost.of_lift hf kl (by rw [hl]; exact GoalOK.bunt s') (by rw [hl]; rfl)
      (by rw [hl]; exact lazRegs_bunt) ?_
    rcases hth with hn | ⟨z', o', eg, hzo⟩
    · exact hn.ok hf kl
    · cases eg
      rcases hzo with e | e
      · rw [e]; exact ThOK.keepF h0.1 kl.keepsM.keepsF
      · rw [e]; exact ThOK.keepF h0.2 kl.keepsM.keepsF

/-- **`[%0 ax]`**: the case returns and keeps the clauses, at every axis. -/
theorem runKeeps_n0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (ax : Nat) : RunKeeps env snd (Nomm.n0 ax) := by
  intro _ sup goal region s hf h0
  simp only [runLCS2]
  split
  · refine (Ret.liftS (bombL_th _ s.g)).mono fun r s' h => ?_
    obtain ⟨⟨kR, hl, hth⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s' := ⟨kR, hsofp, fun _ c hc => ⟨c, by rw [hsoft]; exact hc, rfl⟩⟩
    exact RunPost.of_lift hf kl (by rw [hl]; exact GoalOK.bunt s') (by rw [hl]; rfl)
      (by rw [hl]; exact lazRegs_bunt) (hth.ok hf kl)
  · refine Ret.bind (Ret.liftS (simpleNextL_retT goal s.g)) fun nex s1 h => ?_
    obtain ⟨⟨k1, hc⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s1 := ⟨k1, hsofp, fun _ c hc => ⟨c, by rw [hsoft]; exact hc, rfl⟩⟩
    have hf1 : Fresh s1 := hf.keepM kl.keepsM
    have facts : (∀ e ∈ nex.laz.ents, e ∈ goalEnts goal) ∧
        (∀ x ∈ lazRegs nex.laz, s.g.re ≤ x ∨ x ∈ goalRegs goal) ∧ GoalOK s1 nex.laz ∧ ThOK s1 nex.th := by
      rcases hc with ⟨laz, th, rfl, rfl, eg⟩ | ⟨r, rfl, hr, hge, hb, hbo⟩
      · have es : s1 = s := by
          cases s1; cases s; simp only [GenSf.mk.injEq]; exact ⟨eg, hsoft, hsofp⟩
        rw [es]
        exact ⟨fun e he => he, fun x hx => Or.inr hx, h0.1, h0.2⟩
      · refine ⟨fun e he => (by cases he), fun x hx => ?_, GoalOK.reg hr, ThOK.fresh hf kl hb (by omega)⟩
        have hx' : x ∈ lazRegs (ofSure (lazyReg r) : Lazy LS) := hx
        rw [lazRegs_reg] at hx'
        have hxr : x = r := by simpa using hx'
        exact Or.inl (by omega)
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
      · have hl : l < s.g.bo := Nat.lt_of_not_le fun hle => by rw [hf l hle] at hp; cases hp
        rcases hlow l (Nat.lt_of_lt_of_le hl k1.keep.bo) with h' | ⟨e, he, eo⟩
        · exact Or.inl (by rw [h', hsofp]; exact hp)
        · exact Or.inr ⟨e, hsub e he, eo⟩
      · exact Or.inl (Nat.le_trans k1.keep.bo (horig e'' he'' hsome))

end Formalization.SkaModel.Total
