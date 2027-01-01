import proofs.Sound.Compile.FinBake

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # What `+coerce-lazy` keeps

`+coerce-lazy` with `+coerce-sure` only PUTS OPS IN FRONT of block bodies (`+add-ops`: the moves, and the conses
of `+whole-pre`, which at a soft label go in front of the head block of its call), takes
new registers (`+kern-need`, `+sure-require-look`, `+whole-need`) and adds requests to open soft calls (`+soft-ask`).  So
(`CoKeeps`): `cond.gen`, `tags`, the mode, `bo-gen`, `sofp.gen` are the same; every block keeps its label, its
parameters and its TERMINATOR, and its body is the old body behind new ops; no block appears; every open soft call
keeps every field but `req`, which gains requests in front; no soft call appears.

`MemberSteps.coKeeps`: this at the states of a compile, between the state after `+collapse-shape` and the state
after `+coerce-lazy`.  It is what carries a fact about the terminators or the open calls of the state after
`+run` (R1, R2 of `RunLeaves`) to the state that `+soft-done` closes. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. Steps that only take registers -/

/-- Only `re-gen` changed, and it did not fall. -/
structure ReUp (g g' : Gen TM) : Prop where
  re : g.re ≤ g'.re
  bo : g'.bo = g.bo
  id : g'.id = g.id
  drop : g'.drop = g.drop
  blocks : g'.blocks = g.blocks
  tags : g'.tags = g.tags
  cond : g'.cond = g.cond

theorem ReUp.refl (g : Gen TM) : ReUp g g := ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ReUp.trans {g g' g'' : Gen TM} (h : ReUp g g') (h' : ReUp g' g'') : ReUp g g'' :=
  ⟨Nat.le_trans h.re h'.re, h'.bo.trans h.bo, h'.id.trans h.id, h'.drop.trans h.drop, h'.blocks.trans h.blocks,
    h'.tags.trans h.tags, h'.cond.trans h.cond⟩

theorem ReUp.step (g : Gen TM) : ReUp g { g with re := g.re + 1 } := ⟨Nat.le_succ _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A step of `CM` that, when it returns, changed `re-gen` only. -/
def ReM {α : Type} (m : CM TM α) : Prop := ∀ g a g', m g = some (a, g') → ReUp g g'

theorem ReM.pure {α : Type} (a : α) : ReM (Pure.pure a : CM TM α) := by
  intro g b g' h
  obtain ⟨_, rfl⟩ := pureC_some h
  exact ReUp.refl _

theorem ReM.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} (hm : ReM m) (hf : ∀ a, ReM (f a)) :
    ReM (m >>= f) := by
  intro g b g' h
  obtain ⟨a, g1, h1, h2⟩ := bindC_some h
  exact (hm g a g1 h1).trans (hf a g1 b g' h2)

theorem ReM.re : ReM (Comp.re : CM TM Nat) := by
  intro g a g' h
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (a, g') := h
  cases h'
  exact ReUp.step g

theorem ReM.none {α : Type} : ReM ((fun _ => Option.none) : CM TM α) := fun _ _ _ h => by cases h

theorem ReM.ite {α : Type} {c : Prop} [Decidable c] {a b : CM TM α} (ha : ReM a) (hb : ReM b) :
    ReM (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem kernBoth_reM {kh kt : Nat → List Pole → CM TM (List Pole)} (hh : ∀ x a, ReM (kh x a))
    (ht : ∀ x a, ReM (kt x a)) (r d : Nat) (ops : List Pole) : ReM (kernBoth r d kh kt ops) := by
  unfold kernBoth
  exact ReM.bind ReM.re fun rt => ReM.bind (ht rt ops) fun ops1 => ReM.bind ReM.re fun rh =>
    ReM.bind (hh rh _) fun ops2 => ReM.ite ReM.none (ReM.pure _)

/-- `+kern-need` takes registers only. -/
theorem kernLoop_reM : ∀ (ned : Need) (r : Nat) (ops : List Pole), ReM (kernLoop r ned ops : CM TM (List Pole))
  | Need.none, r, ops => ReM.pure ops
  | Need.this d, r, ops => ReM.ite ReM.none (ReM.pure _)
  | Need.pair p q, r, ops => ReM.bind ReM.re fun rn =>
      kernBoth_reM (fun x a => kernLoop_reM p x a) (fun x a => kernLoop_reM q x a) r rn ops
  | Need.both d h t, r, ops => kernBoth_reM (fun x a => kernLoop_reM h x a) (fun x a => kernLoop_reM t x a) r d ops
  | Need.lax g d h t, r, ops => ReM.ite ReM.none (ReM.pure _)

theorem lookPath_reM : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole),
    ReM (lookPath n axe lop : CM TM (Need × List Pole))
  | axe, hax, n, lop => by
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      intro g a g' h
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      cases n with
      | none =>
        have h' : some ((Need.this g.re, lop), ({ g with re := g.re + 1 } : Gen TM)) = some (a, g') := h
        cases h'
        exact ReUp.step g
      | this r => cases h; exact ReUp.refl _
      | pair p q => cases h; exact ReUp.refl _
      | both r p q => cases h; exact ReUp.refl _
      | lax g0 r p q => cases h; exact ReUp.refl _
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      by_cases hl : n.isLax = true
      · obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        intro g a g' h
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some (a, g') := h
        exact (ReUp.step g).trans (lookPath_reM axe hax (Need.this g.re) _ _ _ _ h')
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1]
        by_cases hc : cap axe = 2
        · rw [ite_eq_left hc]
          exact ReM.bind (lookPath_reM (mas axe) hm _ lop) fun x => by
            obtain ⟨x1, l1⟩ := x
            exact ReM.pure _
        · rw [ite_eq_right hc]
          exact ReM.bind (lookPath_reM (mas axe) hm _ lop) fun x => by
            obtain ⟨x1, l1⟩ := x
            exact ReM.pure _
termination_by axe _ n => (axe, if n.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  · subst_vars
    exact Prod.Lex.right _ (by simp [Need.isLax])
  all_goals exact Prod.Lex.left _ _ (mas_lt axe (by omega))

theorem lookFold_reM : ∀ (l : List Nat) (n : Need × List Pole), ReM (lookFold l n)
  | [], n => ReM.pure n
  | a :: l, n => ReM.bind (by
      unfold lookStep
      by_cases e1 : a = 1
      · rw [ite_eq_left e1]; exact ReM.pure _
      · rw [ite_eq_right e1]
        by_cases e0 : a = 0
        · rw [ite_eq_left e0]; exact ReM.none
        · rw [ite_eq_right e0]; exact lookPath_reM a (by omega) _ _) fun n1 => lookFold_reM l n1

/-- `+sure-require-look` takes registers only. -/
theorem sureRequireLook_reM (sur : Sure LS) : ReM (sureRequireLook sur : CM TM (Need × List Pole)) := by
  rw [sureRequireLook_eq]
  exact lookFold_reM _ _

/-! ## 2. What a step of `+coerce-lazy` keeps -/

/-- The state `s'` is the state `s` with ops put in front of block bodies, new registers taken, and requests
added to open soft calls. -/
structure CoKeeps (s s' : GenSf TM) : Prop where
  re : s.g.re ≤ s'.g.re
  bo : s'.g.bo = s.g.bo
  id : s'.g.id = s.g.id
  drop : s'.g.drop = s.g.drop
  tags : s'.g.tags = s.g.tags
  cond : s'.g.cond = s.g.cond
  sofp : s'.sofp = s.sofp
  blk : ∀ k b, HoonMap.get s.g.blocks k = some b →
    ∃ K, HoonMap.get s'.g.blocks k = some { b with body := K ++ b.body }
  blk0 : ∀ k, HoonMap.get s.g.blocks k = none → HoonMap.get s'.g.blocks k = none
  soft : ∀ o c, HoonMap.get s.soft o = some c → ∃ rq, HoonMap.get s'.soft o = some { c with req := rq ++ c.req }
  soft0 : ∀ o, HoonMap.get s.soft o = none → HoonMap.get s'.soft o = none

theorem CoKeeps.refl (s : GenSf TM) : CoKeeps s s :=
  ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => ⟨[], h⟩, fun _ h => h, fun _ _ h => ⟨[], h⟩,
    fun _ h => h⟩

theorem CoKeeps.trans {s s' s'' : GenSf TM} (h : CoKeeps s s') (h' : CoKeeps s' s'') : CoKeeps s s'' where
  re := Nat.le_trans h.re h'.re
  bo := h'.bo.trans h.bo
  id := h'.id.trans h.id
  drop := h'.drop.trans h.drop
  tags := h'.tags.trans h.tags
  cond := h'.cond.trans h.cond
  sofp := h'.sofp.trans h.sofp
  blk := fun k b hb => by
    obtain ⟨K1, h1⟩ := h.blk k b hb
    obtain ⟨K2, h2⟩ := h'.blk k _ h1
    exact ⟨K2 ++ K1, by rw [h2, List.append_assoc]⟩
  blk0 := fun k hb => h'.blk0 k (h.blk0 k hb)
  soft := fun o c hc => by
    obtain ⟨r1, h1⟩ := h.soft o c hc
    obtain ⟨r2, h2⟩ := h'.soft o _ h1
    exact ⟨r2 ++ r1, by rw [h2, List.append_assoc]⟩
  soft0 := fun o hc => h'.soft0 o (h.soft0 o hc)

theorem CoKeeps.ofRe {s : GenSf TM} {g' : Gen TM} (h : ReUp s.g g') : CoKeeps s ⟨g', s.soft, s.sofp⟩ :=
  ⟨h.re, h.bo, h.id, h.drop, h.tags, h.cond, rfl,
    fun k b hb => ⟨[], by show HoonMap.get g'.blocks k = some b; rw [h.blocks]; exact hb⟩,
    fun k hb => by show HoonMap.get g'.blocks k = none; rw [h.blocks]; exact hb,
    fun _ _ hc => ⟨[], hc⟩, fun _ hc => hc⟩

/-- `+add-ops` puts ops in front of one body. -/
theorem addOps_coKeeps {o : Nat} {ops : List Pole} {s : GenSf TM} {g' : Gen TM} {u : Unit}
    (h : addOps o ops s.g = some (u, g')) : CoKeeps s ⟨g', s.soft, s.sofp⟩ := by
  unfold addOps at h
  by_cases hd : s.g.drop = true
  · rw [ite_eq_left hd] at h
    cases h
    exact CoKeeps.refl s
  · rw [ite_eq_right hd] at h
    cases hb : HoonMap.get s.g.blocks o with
    | none => rw [hb] at h; cases h
    | some b0 =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      refine ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun k b hk => ?_, fun k hk => ?_, fun _ _ hc => ⟨[], hc⟩,
        fun _ hc => hc⟩
      · show ∃ K, HoonMap.get (HoonMap.put s.g.blocks o ({ b0 with body := ops ++ b0.body } : Blob)) k = _
        rw [HoonMap.get_put]
        by_cases e : k = o
        · rw [ite_eq_left e]
          rw [e, hb] at hk
          cases hk
          exact ⟨ops, rfl⟩
        · rw [ite_eq_right e]
          exact ⟨[], hk⟩
      · show HoonMap.get (HoonMap.put s.g.blocks o ({ b0 with body := ops ++ b0.body } : Blob)) k = none
        rw [HoonMap.get_put, ite_eq_right (fun e => by rw [e, hb] at hk; cases hk)]
        exact hk

/-- A step of `CMS` that, when it returns, kept the state in the sense of `CoKeeps`. -/
def KeM {α : Type} (m : CMS TM α) : Prop := ∀ s a s', m s = some (a, s') → CoKeeps s s'

theorem bindS_some {α β : Type} {x : CMS TM α} {f : α → CMS TM β} {s : GenSf TM} {r : β × GenSf TM}
    (h : (x >>= f) s = some r) : ∃ a s1, x s = some (a, s1) ∧ f a s1 = some r := by
  have h' : (x s).bind (fun p => f p.1 p.2) = some r := h
  cases hx : x s with
  | none => rw [hx] at h'; cases h'
  | some p => rw [hx] at h'; exact ⟨p.1, p.2, rfl, h'⟩

theorem KeM.pure {α : Type} (a : α) : KeM (Pure.pure a : CMS TM α) := by
  intro s b s' h
  have h' : some (a, s) = some (b, s') := h
  cases h'
  exact CoKeeps.refl _

theorem KeM.bind {α β : Type} {m : CMS TM α} {f : α → CMS TM β} (hm : KeM m) (hf : ∀ a, KeM (f a)) :
    KeM (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bindS_some h
  exact (hm s a s1 h1).trans (hf a s1 b s' h2)

theorem KeM.crash {α : Type} : KeM (crashS : CMS TM α) := fun _ _ _ h => by cases h

theorem KeM.ite {α : Type} {c : Prop} [Decidable c] {a b : CMS TM α} (ha : KeM a) (hb : KeM b) :
    KeM (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem KeM.liftRe {α : Type} {m : CM TM α} (hm : ReM m) : KeM (liftS m) := by
  intro s a s' h
  obtain ⟨g', h1, rfl⟩ := liftS_some h
  exact CoKeeps.ofRe (hm _ _ _ h1)

theorem KeM.addOps (o : Nat) (ops : List Pole) : KeM (liftS (addOps o ops : CM TM Unit)) := by
  intro s a s' h
  obtain ⟨g', h1, rfl⟩ := liftS_some h
  exact addOps_coKeeps h1

theorem KeM.kernAdd (o r : Nat) (n : Need) :
    KeM (liftS (do let ops ← kernNeed r n; Comp.addOps o ops : CM TM Unit)) := by
  intro s a s' h
  obtain ⟨g', h1, rfl⟩ := liftS_some h
  obtain ⟨ops, g1, h2, h3⟩ := bindC_some h1
  have k1 : CoKeeps s ⟨g1, s.soft, s.sofp⟩ := CoKeeps.ofRe (kernLoop_reM n r [] _ _ _ h2)
  have k2 : CoKeeps (⟨g1, s.soft, s.sofp⟩ : GenSf TM) ⟨g', s.soft, s.sofp⟩ :=
    addOps_coKeeps (s := ⟨g1, s.soft, s.sofp⟩) h3
  exact k1.trans k2

/-- `+soft-ask` adds one request to one open call. -/
theorem KeM.softAsk (l src : Nat) (ned : Need) (x : Nat) : KeM (softAsk l src ned x : CMS TM Unit) := by
  intro s a s' h
  by_cases hd : s.g.drop = true
  · unfold Comp.softAsk at h
    rw [ite_eq_left hd] at h
    cases h
    exact CoKeeps.refl _
  · obtain ⟨p, node, pre, c, _, _, hc, rfl⟩ := softAsk_some h (by simpa using hd)
    refine ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ hb => ⟨[], hb⟩, fun _ hb => hb, fun o c0 hc0 => ?_,
      fun o hc0 => ?_⟩
    · show ∃ rq, HoonMap.get (HoonMap.put s.soft p.o { c with req := (src, ned, node, pre) :: c.req }) o = _
      rw [HoonMap.get_put]
      by_cases e : o = p.o
      · rw [ite_eq_left e]
        rw [e, hc] at hc0
        cases hc0
        exact ⟨[(src, ned, node, pre)], rfl⟩
      · rw [ite_eq_right e]
        exact ⟨[], hc0⟩
    · show HoonMap.get (HoonMap.put s.soft p.o { c with req := (src, ned, node, pre) :: c.req }) o = none
      rw [HoonMap.get_put, ite_eq_right (fun e => by rw [e, hc] at hc0; cases hc0)]
      exact hc0

theorem sureNoneS_keM (o : Nat) (sof : Option SoftPart) (up : Option (Nat × Nat × Nat)) (tgt : Need) :
    KeM (sureNoneS o sof up tgt : CMS TM Unit) := by
  unfold sureNoneS
  refine KeM.ite (KeM.pure _) ?_
  cases up with
  | none => exact KeM.crash
  | some u =>
    obtain ⟨r, a, pos⟩ := u
    cases sof with
    | none => exact KeM.kernAdd o r _
    | some _ => exact KeM.softAsk o r _ pos

/-- The loop of `+coerce-sure`. -/
theorem sureLoopS_keM (o blk : Nat) (sof : Option SoftPart) : ∀ (ned : Need) (up : Option (Nat × Nat × Nat))
    (x : Nat) (tgt : Need), KeM (sureLoopS o blk sof up x ned tgt : CMS TM Unit)
  | Need.none, up, x, tgt => by
    rw [sureLoopS]
    exact sureNoneS_keM o sof up tgt
  | Need.lax _ _ _ _, up, x, tgt => by
    rw [sureLoopS]
    exact KeM.crash
  | Need.this r, up, x, tgt => by
    cases sof with
    | none => simp only [sureLoopS]; exact KeM.kernAdd o r tgt
    | some _ => simp only [sureLoopS]; exact KeM.softAsk o r tgt x
  | Need.pair p q, up, x, tgt => by
    cases tgt with
    | none => rw [sureLoopS]; exact KeM.pure _
    | lax g r th tt =>
      rw [sureLoopS]
      exact KeM.bind (KeM.addOps blk _) fun _ => KeM.bind (sureLoopS_keM o blk sof p _ _ th) fun _ =>
        sureLoopS_keM o blk sof q _ _ tt
    | pair tp tq =>
      rw [sureLoopS]
      exact KeM.bind (sureLoopS_keM o blk sof p _ _ tp) fun _ => sureLoopS_keM o blk sof q _ _ tq
    | this d =>
      rw [sureLoopS]
      · exact sureNoneS_keM o sof up _
      all_goals (intros; contradiction)
    | both d th tt =>
      rw [sureLoopS]
      · exact sureNoneS_keM o sof up _
      all_goals (intros; contradiction)
  | Need.both r h t, up, x, tgt => by
    cases tgt with
    | none => rw [sureLoopS]; exact KeM.pure _
    | this d => rw [sureLoopS]; exact KeM.ite KeM.crash (KeM.addOps blk _)
    | lax g d th tt => rw [sureLoopS]; exact KeM.addOps blk _
    | pair tp tq =>
      rw [sureLoopS]
      exact KeM.ite (KeM.softAsk o r _ x)
        (KeM.bind (sureLoopS_keM o blk sof h _ _ tp) fun _ => sureLoopS_keM o blk sof t _ _ tq)
    | both d th tt =>
      rw [sureLoopS]
      exact KeM.ite KeM.crash (KeM.ite (KeM.softAsk o r _ x) (KeM.bind (KeM.addOps blk _) fun _ =>
        KeM.bind (sureLoopS_keM o blk sof h _ _ th) fun _ => sureLoopS_keM o blk sof t _ _ tt))

/-- `+whole-need` only takes registers. -/
theorem wholeNeed_reM : ∀ (ned : Need), ReM (wholeNeed ned : CM TM (Need × List Pole))
  | Need.none => by rw [wholeNeed]; exact ReM.none
  | Need.lax _ _ _ _ => by rw [wholeNeed]; exact ReM.none
  | Need.this r => by rw [wholeNeed]; exact ReM.pure _
  | Need.both r h t => by rw [wholeNeed]; exact ReM.pure _
  | Need.pair p q => by
    rw [wholeNeed]
    refine ReM.bind (wholeNeed_reM p) fun x => ?_
    obtain ⟨h, a⟩ := x
    refine ReM.bind (wholeNeed_reM q) fun y => ?_
    obtain ⟨t, b⟩ := y
    refine ReM.bind ReM.re fun w => ?_
    split
    · exact ReM.pure _
    · exact ReM.none

/-- `+whole-pre` only takes registers. -/
theorem wholePre_reM : ∀ (ned tar : Need) (kon : List Pole), ReM (wholePre ned tar kon : CM TM (Need × List Pole))
  | Need.none, tar, kon => by simp only [wholePre]; exact ReM.pure _
  | Need.this _, tar, kon => by simp only [wholePre]; exact ReM.pure _
  | Need.both _ _ _, tar, kon => by simp only [wholePre]; exact ReM.pure _
  | Need.lax _ _ _ _, tar, kon => by simp only [wholePre]; exact ReM.pure _
  | Need.pair p q, tar, kon => by
    cases tar with
    | none => simp only [wholePre]; exact ReM.pure _
    | this d =>
      simp only [wholePre]
      refine ReM.bind (wholeNeed_reM _) fun x => ?_
      obtain ⟨bot, ops⟩ := x
      exact ReM.pure _
    | both d th tt =>
      simp only [wholePre]
      refine ReM.bind (wholeNeed_reM _) fun x => ?_
      obtain ⟨bot, ops⟩ := x
      exact ReM.pure _
    | lax g d th tt =>
      simp only [wholePre]
      refine ReM.bind (wholePre_reM p th kon) fun x => ?_
      obtain ⟨h, kon1⟩ := x
      refine ReM.bind (wholePre_reM q tt kon1) fun y => ?_
      obtain ⟨t, kon2⟩ := y
      exact ReM.pure _
    | pair tp tq =>
      simp only [wholePre]
      refine ReM.bind (wholePre_reM p tp kon) fun x => ?_
      obtain ⟨h, kon1⟩ := x
      refine ReM.bind (wholePre_reM q tq kon1) fun y => ?_
      obtain ⟨t, kon2⟩ := y
      exact ReM.pure _

theorem softHead_keM (o : Nat) : KeM (softHead o : CMS TM Nat) := by
  intro s a s' h
  unfold softHead at h
  cases hc : HoonMap.get s.soft o with
  | none => rw [hc] at h; cases h
  | some c => rw [hc] at h; cases h; exact CoKeeps.refl _

/-- The end of `+coerce-sure`: the conses to the head block of a soft call are ops in front of a body. -/
theorem coerceKon_keM (sof : Option SoftPart) (top bot : Need) (kon : List Pole) :
    KeM (coerceKon sof top bot kon : CMS TM (Need × List Pole)) := by
  unfold coerceKon
  refine KeM.bind (fun s a s' h => by cases h; exact CoKeeps.refl _) fun s => ?_
  refine KeM.ite (KeM.pure _) ?_
  cases sof with
  | none => exact KeM.pure _
  | some p => exact KeM.bind (softHead_keM p.o) fun h => KeM.bind (KeM.addOps h kon) fun _ => KeM.pure _

theorem konAdd_keM (o : Nat) (kon : List Pole) : KeM (konAdd o kon : CMS TM Unit) := by
  unfold konAdd
  exact KeM.ite (KeM.pure _) (KeM.addOps o kon)

/-- `+coerce-sure`. -/
theorem coerceLazyS_keM (ned : Need) (o : Nat) (sur : Sure LS) (less : Cape) :
    KeM (coerceLazyS ned o sur less : CMS TM (Need × List Pole)) := by
  unfold coerceLazyS
  refine KeM.bind (fun s a s' h => by cases h; exact CoKeeps.refl _) fun sof => ?_
  refine KeM.bind (m := (match sof with
    | Option.none => Pure.pure true
    | some _ => softSane o sur : CMS TM Bool)) ?_ fun sane => ?_
  · cases sof with
    | none => exact KeM.pure _
    | some _ =>
      intro s a s' h0
      have h : softSane o sur s = some (a, s') := h0
      unfold softSane at h
      cases hp : HoonMap.get s.sofp o with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        simp only [Option.bind_some] at h
        cases hl : softLook p sur.lok with
        | none => rw [hl] at h; cases h
        | some b => rw [hl] at h; cases h; exact CoKeeps.refl _
  · refine KeM.ite KeM.crash ?_
    refine KeM.bind (KeM.liftRe fun g a g' h => by
      cases hc : coerceLok sur.lok less ned with
      | none => rw [hc] at h; cases h
      | some l => rw [hc] at h; cases h; exact ReUp.refl _) fun lok => ?_
    split
    refine KeM.bind (KeM.liftRe (sureRequireLook_reM _)) fun tl => ?_
    obtain ⟨tgt, lop⟩ := tl
    refine KeM.ite KeM.crash (KeM.bind (KeM.addOps _ _) fun _ => ?_)
    refine KeM.bind (KeM.liftRe (wholePre_reM ned tgt [])) fun bk => ?_
    obtain ⟨bot, kon⟩ := bk
    exact KeM.bind (sureLoopS_keM o _ sof bot _ _ tgt) fun _ => coerceKon_keM sof ned bot kon

/-- The gate of the walk over the entries. -/
theorem coerceEntS_keM (ned : Need) (less : Cape) (o : Nat) (sur : Sure LS) :
    KeM (coerceEntS ned less o sur : CMS TM Unit) := by
  unfold coerceEntS
  refine KeM.bind (coerceLazyS_keM ned o sur less) fun x => ?_
  obtain ⟨bot, kon⟩ := x
  exact konAdd_keM o kon

theorem walkEntsS_keM {f : Nat → Sure LS → CMS TM Unit} (hf : ∀ o s, KeM (f o s)) :
    ∀ es : List (LazyEnt LS), KeM (walkEntsS f es)
  | [] => KeM.pure _
  | e :: rest => KeM.bind (hf e.o e.sure) fun _ => walkEntsS_keM hf rest

/-- **`+coerce-lazy` keeps the labels, the parameters and the terminators of the blocks, `cond.gen`, `sofp.gen`
and every field of an open soft call but its requests.** -/
theorem coerceLazyLS_keM (ned : Need) (less : Cape) (o : Nat) (laz : Lazy LS) :
    KeM (coerceLazyLS ned less o laz : CMS TM Unit) := by
  unfold coerceLazyLS
  refine KeM.bind (coerceLazyS_keM ned o laz.sure less) fun x => ?_
  obtain ⟨ned1, kon⟩ := x
  exact KeM.bind (walkEntsS_keM (fun o s => coerceEntS_keM ned1 less o s) laz.ents) fun _ => konAdd_keM o kon

/-- The same at the states of a compile. -/
theorem MemberSteps.coKeeps {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm}
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) :
    CoKeeps { S.s1 with g := S.g2 } S.s3 :=
  coerceLazyLS_keM S.nedF S.cape S.nex.th.there S.nex.laz _ _ _ S.coerce

/-- From the state after `+run` to the state that `+soft-done` closes: the proxies are the same, a block keeps
its parameters and its terminator, no block appears, an open soft call keeps its fields but `req`. -/
theorem MemberSteps.run_to_done {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm}
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) :
    S.s3.g.cond = S.s1.g.cond ∧ S.s3.g.drop = S.s1.g.drop ∧ S.s3.g.bo = S.s1.g.bo ∧ S.s3.sofp = S.s1.sofp ∧
    (∀ k b', HoonMap.get S.s3.g.blocks k = some b' →
      ∃ b0, HoonMap.get S.s1.g.blocks k = some b0 ∧ b'.par = b0.par ∧ b'.fin = b0.fin) ∧
    (∀ k b0, HoonMap.get S.s1.g.blocks k = some b0 → (HoonMap.get S.s3.g.blocks k).isSome = true) ∧
    (∀ o c', HoonMap.get S.s3.soft o = some c' →
      ∃ c rq, HoonMap.get S.s1.soft o = some c ∧ c' = { c with req := rq ++ c.req }) := by
  have K := S.coKeeps
  obtain ⟨hg2, _, _, _, _⟩ := S.alloc
  have e2 : ∀ k, HoonMap.get S.g2.blocks k = HoonMap.get S.s1.g.blocks k := fun k => by rw [hg2]
  refine ⟨?_, ?_, ?_, K.sofp, fun k b' hb' => ?_, fun k b0 hb0 => ?_, fun o c' hc' => ?_⟩
  · rw [K.cond]; show S.g2.cond = _; rw [hg2]
  · rw [K.drop]; show S.g2.drop = _; rw [hg2]
  · rw [K.bo]; show S.g2.bo = _; rw [hg2]
  · cases h1 : HoonMap.get S.s1.g.blocks k with
    | none =>
      have := K.blk0 k (by show HoonMap.get S.g2.blocks k = none; rw [e2, h1])
      rw [this] at hb'; cases hb'
    | some b0 =>
      obtain ⟨Kk, hk⟩ := K.blk k b0 (by show HoonMap.get S.g2.blocks k = some b0; rw [e2, h1])
      rw [hk] at hb'
      cases hb'
      exact ⟨b0, rfl, rfl, rfl⟩
  · obtain ⟨Kk, hk⟩ := K.blk k b0 (by show HoonMap.get S.g2.blocks k = some b0; rw [e2, hb0])
    rw [hk]; rfl
  · cases h1 : HoonMap.get S.s1.soft o with
    | none =>
      have := K.soft0 o h1
      rw [this] at hc'; cases hc'
    | some c =>
      obtain ⟨rq, hr⟩ := K.soft o c h1
      rw [hr] at hc'
      cases hc'
      exact ⟨c, rq, rfl, rfl⟩

end Formalization.SkaModel.RunSpec
