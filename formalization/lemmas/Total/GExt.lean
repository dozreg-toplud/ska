import lemmas.Total.GFree

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The path clauses when blocks are added (track TOT, run twenty-four, task 1)

A general step on block graphs, for the flag path of `+soft-emit` (a deferred `%mean`): `G'` has the blocks of `G`
and NEW blocks at the labels of a set `N`.  Every new block has a HOME `π x` among the old ones; an edge of `G'`
stays in a home or is one edge of `G` between the homes.  An old block keeps its parameters; a read of it is a
read of the block before (behind ops whose definitions it keeps), or of a register that an earlier op of it
defines, or of a register that was AVAILABLE at it before (`avOf G 0`); a definition of it is one of the block
before at the same place, or of a fresh register.  The caller gives the registers `A2 x` that are available at
each new block `x`, with the local facts of the jumps and the reads.  `Mv`: the registers whose definitions move
from old blocks to new ones.

* `gInv_ext`: the four path clauses of `G` give those of `G'`.
* `GExt.av`: what was available at an old block is available at it behind the step; `GExt.avN`: what `A2` gives
  at a new block is available there.
* `GExt.dom`: an old block that every path to an old block `t` passed is passed by every path to `t` behind the
  step, when it is the home of no new block.
* `gDom_step`, `gDom_av`, `gDom_def`, `avOf_one`: every path that passes `a` passes its one successor; a register
  available at (defined by) a block that every path to `t` passes is available at `t`; what a block with one
  predecessor has available.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## Blocks that every path passes -/

/-- Every path from `e` to `t` has passed the block `a`. -/
def GDom (G : BG) (e a t : Nat) : Prop := ∀ p, GPath G e (t :: p) → a ∈ p

/-- The part of a path up to one of its blocks is a path. -/
theorem gPath_suffix {G : BG} {e : Nat} {l : List Nat} (h : GPath G e l) :
    ∀ (l1 : List Nat) (a : Nat) (l2 : List Nat), l = l1 ++ a :: l2 → GPath G e (a :: l2) := by
  induction h with
  | start =>
    intro l1 a l2 e1
    cases l1 with
    | nil => cases e1; exact GPath.start
    | cons c l1 =>
      have e1 : [e] = c :: (l1 ++ a :: l2) := e1
      have e2 := (List.cons.inj e1).2
      cases l1 with
      | nil => cases e2
      | cons _ _ => cases e2
  | @step p0 o0 b j hp0 hb hj ih =>
    intro l1 a l2 e1
    cases l1 with
    | nil => cases e1; exact GPath.step hp0 hb hj
    | cons c l1 =>
      have e1 : j.there :: o0 :: p0 = c :: (l1 ++ a :: l2) := e1
      exact ih l1 a l2 (List.cons.inj e1).2

/-- A register available at a block that every path to `t` passes is available at `t`. -/
theorem gDom_av {G : BG} {e a t r : Nat} (hd : GDom G e a t) (ha : avOf G e a r) : avOf G e t r := by
  intro p hp
  obtain ⟨l1, l2, e1⟩ := List.append_of_mem (hd p hp)
  have hp2 : GPath G e (a :: l2) := gPath_suffix hp (t :: l1) a l2 (by rw [e1]; rfl)
  obtain ⟨o', ho', b', hb', hr⟩ := ha l2 hp2
  exact ⟨o', by rw [e1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ho'), b', hb', hr⟩

/-- A register defined by a block that every path to `t` passes is available at `t`. -/
theorem gDom_def {G : BG} {e a t r : Nat} {b : Blob} (hd : GDom G e a t) (hb : G a = some b)
    (hr : r ∈ blockDefs b) : avOf G e t r := fun p hp => ⟨a, hd p hp, b, hb, hr⟩

/-- Every path that passes `a` on its way to `t` passes the one successor `c` of `a`, when `t` is not `c`. -/
theorem gDom_step {G : BG} {e a c t : Nat} (hd : GDom G e a t)
    (hs : ∀ b j, G a = some b → j ∈ getJmps b.fin → j.there = c) (ht : t ≠ c) : GDom G e c t := by
  have key : ∀ l, GPath G e l → ∀ x p, l = x :: p → a ∈ p → c ∈ p ∨ x = c := by
    intro l hl
    induction hl with
    | start => intro x p e1 ha; cases e1; cases ha
    | @step p0 o0 b j hp0 hb hj ih =>
      intro x p e1 ha
      cases e1
      rcases List.mem_cons.1 ha with c1 | c1
      · subst c1
        exact Or.inr (hs b j hb hj)
      · rcases ih o0 p0 rfl c1 with c2 | c2
        · exact Or.inl (List.mem_cons_of_mem _ c2)
        · exact Or.inl (by rw [c2]; exact List.mem_cons_self)
  intro p hp
  exact (key _ hp t p rfl (hd p hp)).resolve_right ht

/-- What is available at a block with one predecessor: what was available at the predecessor or is defined by
it. -/
theorem avOf_one {G : BG} {e a c r : Nat} {b : Blob} (hb : G a = some b)
    (hp : ∀ x bx j, G x = some bx → j ∈ getJmps bx.fin → j.there = c → x = a) (hce : c ≠ e)
    (ha : avOf G e a r ∨ r ∈ blockDefs b) : avOf G e c r := by
  intro p hp0
  have key : ∀ l, GPath G e l → ∀ p, l = c :: p → ∃ p1, p = a :: p1 ∧ GPath G e (a :: p1) := by
    intro l hl
    cases hl with
    | start => intro p e1; cases e1; exact absurd rfl hce
    | @step p0 o0 b0 j hp1 hb0 hj =>
      intro p e1
      have e2 := (List.cons.inj e1).1
      have e3 := (List.cons.inj e1).2
      have := hp o0 b0 j hb0 hj e2
      subst this
      exact ⟨p0, e3.symm, hp1⟩
  obtain ⟨p1, e1, hp1⟩ := key _ hp0 p rfl
  rcases ha with c1 | c1
  · obtain ⟨o', ho', b', hb', hr⟩ := c1 p1 hp1
    exact ⟨o', by rw [e1]; exact List.mem_cons_of_mem _ ho', b', hb', hr⟩
  · exact ⟨a, by rw [e1]; exact List.mem_cons_self, b, hb, c1⟩

/-! ## The step -/

/-- **The local facts of the step** (see the head of the file). -/
structure GExt (G G' : BG) (N : Nat → Prop) (π : Nat → Nat) (A2 : Nat → Nat → Prop) (Mv : Nat → Prop) : Prop where
  /-- the entry is old, the new labels held no block, the old blocks jump to old labels -/
  ent : ¬ N 0
  fresh : ∀ x, N x → G x = none
  closed : ∀ x b j, G x = some b → j ∈ getJmps b.fin → ¬ N j.there
  /-- the homes -/
  πold : ∀ x, ¬ N x → π x = x
  πnew : ∀ x, N x → ¬ N (π x)
  /-- an edge behind the step stays in a home or is one edge before, between the homes -/
  edge : ∀ x b j, G' x = some b → j ∈ getJmps b.fin →
    π j.there = π x ∨ ∃ b0 j0, G (π x) = some b0 ∧ j0 ∈ getJmps b0.fin ∧ j0.there = π j.there
  /-- an old block behind the step was a block, with the same parameters -/
  oldPar : ∀ x b', ¬ N x → G' x = some b' → ∃ b, G x = some b ∧ b.par = b'.par
  /-- a read of an old block: of a register that an earlier op of the block defines, of one that was available at
  the block and has a definition, or a read of the block before, behind ops whose definitions the block keeps -/
  oldRead : ∀ x b' i r, ¬ N x → G' x = some b' → ReadAt b' i r →
    r ∈ (b'.body.take i).filterMap aliasDst ∨ (avOf G 0 x r ∧ GDefd G' r) ∨
      ∃ b i0, G x = some b ∧ ReadAt b i0 r ∧
        ∀ d ∈ (b.body.take i0).filterMap aliasDst, d ∈ (b'.body.take i).filterMap aliasDst
  /-- a definition of an old block: of the block before, at the same place, or of a fresh register -/
  oldDef : ∀ (x : Nat) (b' : Blob) (i : Nat) (op : Pole) (r : Nat), ¬ N x → G' x = some b' →
    b'.body[i]? = some op → aliasDst op = some r →
    (∃ b, G x = some b ∧ b.body[i]? = some op) ∨ (¬ GDefd G r ∧ ¬ GRead G r)
  /-- a jump of an old block that passes a register is a jump of the block before -/
  oldJ : ∀ x b' j r, ¬ N x → G' x = some b' → j ∈ getJmps b'.fin → some r ∈ j.args →
    ∃ b, G x = some b ∧ j ∈ getJmps b.fin
  /-- an edge between old blocks is an edge before, from a block whose definitions are kept -/
  eOO : ∀ x b' j, ¬ N x → G' x = some b' → j ∈ getJmps b'.fin → ¬ N j.there →
    ∃ b j0, G x = some b ∧ j0 ∈ getJmps b.fin ∧ j0.there = j.there ∧ ∀ r ∈ blockDefs b, r ∈ blockDefs b'
  /-- the three other kinds of edges -/
  eON : ∀ x b' j r, ¬ N x → G' x = some b' → j ∈ getJmps b'.fin → N j.there → GFrom G 0 x → A2 j.there r →
    avOf G 0 x r ∨ r ∈ blockDefs b'
  eNN : ∀ x b j r, N x → G' x = some b → j ∈ getJmps b.fin → N j.there → A2 j.there r → A2 x r ∨ r ∈ blockDefs b
  eNO : ∀ x b j r, N x → G' x = some b → j ∈ getJmps b.fin → ¬ N j.there → GFrom G 0 (π x) →
    avOf G 0 j.there r → A2 x r ∨ r ∈ blockDefs b
  /-- the reads of a new block -/
  nR : ∀ x b i r, N x → G' x = some b → GFrom G 0 (π x) → ReadAt b i r → GDefd G' r →
    r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst ∨ A2 x r
  nRd : ∀ x b i r, N x → G' x = some b → GFrom G 0 (π x) → ReadAt b i r → GDefd G' r
  /-- the definitions are kept, perhaps at another place -/
  defsKeep : ∀ r, GDefd G r → GDefd G' r
  /-- a new block defines a moved register, or one that no old block defines or reads -/
  mvDefd : ∀ r, Mv r → GDefd G r
  nDef : ∀ x b r, N x → G' x = some b → r ∈ blockDefs b → Mv r ∨ (¬ GDefd G r ∧ ¬ GRead G r)
  /-- a moved register is not defined at an old place any more -/
  mvGone : ∀ r x k x', Mv r → ¬ N x → N x' → GFrom G 0 x → GFrom G 0 (π x') → GDefSite G r (x, k) →
    GDefSite G' r (x, k) → False
  nUniq : ∀ r s s', N s.1 → N s'.1 → GDefSite G' r s → GDefSite G' r s' → s = s'
  /-- a fresh register defined at an old block is defined nowhere else -/
  frOld : ∀ r s s', ¬ N s.1 → ¬ GDefd G r → GDefSite G' r s → GDefSite G' r s' → s' = s
  /-- the parameters of the new blocks and the arguments of their jumps (`nArg` has both reaches, the one behind
  the step and the one of the homes before it: a new block may pass a parameter of another new block of the same
  home, and only the order of the new blocks refutes that the other is below the target) -/
  nPar : ∀ z bz r, N z → G' z = some bz → r ∈ bz.par →
    ∀ y b j, G y = some b → j ∈ getJmps b.fin → some r ∉ j.args
  nArg : ∀ y b j r z bz, N y → G' y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
    GFrom G' j.there z → GFrom G (π j.there) (π z) → G' z = some bz → r ∉ bz.par

section ext

variable {G G' : BG} {N : Nat → Prop} {π : Nat → Nat} {A2 : Nat → Nat → Prop} {Mv : Nat → Prop}

theorem GExt.step (X : GExt G G' N π A2 Mv) {x : Nat} {b : Blob} {j : Jmp} (hb : G' x = some b)
    (hj : j ∈ getJmps b.fin) : GFrom G (π x) (π j.there) := by
  rcases X.edge x b j hb hj with c | ⟨b0, j0, hb0, hj0, e0⟩
  · rw [c]; exact GFrom.refl _
  · rw [← e0]; exact GFrom.step hb0 hj0 (GFrom.refl _)

/-- **Reach behind the step is reach of the homes before it.** -/
theorem GExt.reach (X : GExt G G' N π A2 Mv) {x z : Nat} (hf : GFrom G' x z) : GFrom G (π x) (π z) := by
  induction hf with
  | refl x => exact GFrom.refl _
  | @step x z b j hb hj _ ih => exact (X.step hb hj).trans ih

theorem GExt.reach0 (X : GExt G G' N π A2 Mv) {x : Nat} (hf : GFrom G' 0 x) : GFrom G 0 (π x) := by
  have := X.reach hf
  rwa [X.πold 0 X.ent] at this

/-- **A path behind the step and a path of the homes before it.** -/
theorem GExt.proj (X : GExt G G' N π A2 Mv) {l : List Nat} (h : GPath G' 0 l) :
    ∀ x p, l = x :: p → ∃ p0, GPath G 0 (π x :: p0) ∧ ∀ y ∈ p0, ∃ y' ∈ p, π y' = y := by
  induction h with
  | start =>
    intro x p e1
    cases e1
    exact ⟨[], by rw [X.πold 0 X.ent]; exact GPath.start, fun y hy => by cases hy⟩
  | @step p1 o1 b j hp1 hb hj ih =>
    intro x p e1
    cases e1
    obtain ⟨p0, hp0, hsub⟩ := ih o1 p1 rfl
    rcases X.edge o1 b j hb hj with c | ⟨b0, j0, hb0, hj0, e0⟩
    · exact ⟨p0, by rw [c]; exact hp0, fun y hy => by
        obtain ⟨y', hy', e⟩ := hsub y hy
        exact ⟨y', List.mem_cons_of_mem _ hy', e⟩⟩
    · refine ⟨π o1 :: p0, by rw [← e0]; exact GPath.step hp0 hb0 hj0, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with c | c
      · exact ⟨o1, List.mem_cons_self, c.symm⟩
      · obtain ⟨y', hy', e⟩ := hsub y c
        exact ⟨y', List.mem_cons_of_mem _ hy', e⟩

/-- **A block that every path passed is passed behind the step**, when it is the home of itself only. -/
theorem GExt.dom (X : GExt G G' N π A2 Mv) {a t : Nat} (ha : ∀ y, π y = a → y = a) (ht : ¬ N t)
    (hd : GDom G 0 a t) : GDom G' 0 a t := by
  intro p hp
  obtain ⟨p0, hp0, hsub⟩ := X.proj hp t p rfl
  rw [X.πold t ht] at hp0
  obtain ⟨y', hy', e⟩ := hsub a (hd p0 hp0)
  rw [ha y' e] at hy'
  exact hy'

/-- A register with a definition behind the step that an old block read had one before. -/
theorem GExt.defdOld (X : GExt G G' N π A2 Mv) {r : Nat} (hd : GDefd G' r) (hr : GRead G r) : GDefd G r := by
  obtain ⟨k, b', hb', hrb⟩ := hd
  by_cases hk : N k
  · rcases X.nDef k b' r hk hb' hrb with c | c
    · exact X.mvDefd r c
    · exact absurd hr c.2
  · obtain ⟨b, hb, hpar⟩ := X.oldPar k b' hk hb'
    have hrb : r ∈ b'.par ++ b'.body.filterMap aliasDst := hrb
    rcases List.mem_append.1 hrb with c | c
    · exact ⟨k, b, hb, by
        show r ∈ b.par ++ b.body.filterMap aliasDst
        rw [hpar]; exact List.mem_append_left _ c⟩
    · obtain ⟨op, hop, hdst⟩ := List.mem_filterMap.1 c
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hop
      rcases X.oldDef k b' i op r hk hb' hi hdst with ⟨b2, hb2, hi2⟩ | c2
      · exact ⟨k, b2, hb2, dst_mem hi2 hdst⟩
      · exact absurd hr c2.2

/-- **What is available behind the step.** -/
def avExt (G : BG) (N : Nat → Prop) (A2 : Nat → Nat → Prop) (x r : Nat) : Prop :=
  (N x ∧ A2 x r) ∨ (¬ N x ∧ avOf G 0 x r)

theorem GExt.avOK (X : GExt G G' N π A2 Mv) (hG : GInv (fun _ => False) G 0) : AvOK G' 0 (avExt G N A2) := by
  have hA := av_of_first hG.gFirst
  refine ⟨fun r hr => ?_, fun x b j hx hb hj r hr => ?_, fun x b i r hx hb hr hd => ?_⟩
  · rcases hr with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact X.ent h1
    · exact hA.ent r h2
  · have hxG := X.reach0 hx
    by_cases hxN : N x
    · by_cases hjN : N j.there
      · rcases hr with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (X.eNN x b j r hxN hb hj hjN h2).imp (fun a => Or.inl ⟨hxN, a⟩) id
        · exact absurd hjN h1
      · rcases hr with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hjN
        · exact (X.eNO x b j r hxN hb hj hjN hxG h2).imp (fun a => Or.inl ⟨hxN, a⟩) id
    · rw [X.πold x hxN] at hxG
      by_cases hjN : N j.there
      · rcases hr with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (X.eON x b j r hxN hb hj hjN hxG h2).imp (fun a => Or.inr ⟨hxN, a⟩) id
        · exact absurd hjN h1
      · rcases hr with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hjN
        · obtain ⟨bG, j0, hbG, hj0, e0, hdf⟩ := X.eOO x b j hxN hb hj hjN
          rw [← e0] at h2
          exact (hA.edge x bG j0 hxG hbG hj0 r h2).imp (fun a => Or.inr ⟨hxN, a⟩) (hdf r)
  · have hxG := X.reach0 hx
    by_cases hxN : N x
    · rcases X.nR x b i r hxN hb hxG hr hd with c | c | c
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inl ⟨hxN, c⟩))
    · rw [X.πold x hxN] at hxG
      rcases X.oldRead x b i r hxN hb hr with c | ⟨c, _⟩ | ⟨bG, i0, hbG, hrG, hsub⟩
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inr ⟨hxN, c⟩))
      · have hdG : GDefd G r := X.defdOld hd ⟨x, bG, i0, hbG, hrG⟩
        obtain ⟨b2, hb2, hpar⟩ := X.oldPar x b hxN hb
        rw [hbG] at hb2
        cases hb2
        rcases hA.read x bG i0 r hxG hbG hrG hdG with c | c | c
        · exact Or.inl (by rw [← hpar]; exact c)
        · exact Or.inr (Or.inl (hsub r c))
        · exact Or.inr (Or.inr (Or.inr ⟨hxN, c⟩))

/-- What was available at an old block is available at it behind the step. -/
theorem GExt.av (X : GExt G G' N π A2 Mv) (hG : GInv (fun _ => False) G 0) {x r : Nat} (hx : ¬ N x)
    (h : avOf G 0 x r) : avOf G' 0 x r :=
  fun p hp => av_path (X.avOK hG) hp x p rfl r (Or.inr ⟨hx, h⟩)

/-- What the caller's `A2` gives at a new block is available there. -/
theorem GExt.avN (X : GExt G G' N π A2 Mv) (hG : GInv (fun _ => False) G 0) {x r : Nat} (hx : N x)
    (h : A2 x r) : avOf G' 0 x r :=
  fun p hp => av_path (X.avOK hG) hp x p rfl r (Or.inl ⟨hx, h⟩)

/-- A place of an old block that defines a register: a place before, or the register is fresh. -/
theorem GExt.oldSite (X : GExt G G' N π A2 Mv) {r x : Nat} {k : Option Nat} (hx : ¬ N x)
    (hd : GDefSite G' r (x, k)) : GDefSite G r (x, k) ∨ ¬ GDefd G r := by
  cases k with
  | none =>
    obtain ⟨b', hb', hr⟩ := hd
    obtain ⟨b, hb, hpar⟩ := X.oldPar x b' hx hb'
    exact Or.inl ⟨b, hb, by rw [hpar]; exact hr⟩
  | some i =>
    obtain ⟨b', op, hb', hop, hdst⟩ := hd
    rcases X.oldDef x b' i op r hx hb' hop hdst with ⟨b, hb, hi⟩ | c
    · exact Or.inl ⟨b, op, hb, hi, hdst⟩
    · exact Or.inr c.1

/-- **The four path clauses behind the step.** -/
theorem gInv_ext (X : GExt G G' N π A2 Mv) (hG : GInv (fun _ => False) G 0) : GInv (fun _ => False) G' 0 := by
  refine ⟨?_, first_of_av (X.avOK hG), ?_, ?_⟩
  · -- down
    intro y b j hb hj r hr z bz hz hbz
    by_cases hyN : N y
    · exact X.nArg y b j r z bz hyN hb hj hr hz (X.reach hz) hbz
    · obtain ⟨bG, hbG, hjG⟩ := X.oldJ y b j r hyN hb hj hr
      have hjt := X.closed y bG j hbG hjG
      by_cases hzN : N z
      · exact fun hm => X.nPar z bz r hzN hbz hm y bG j hbG hjG hr
      · obtain ⟨bzG, hbzG, hpar⟩ := X.oldPar z bz hzN hbz
        rw [← hpar]
        have hzG := X.reach hz
        rw [X.πold _ hjt, X.πold z hzN] at hzG
        exact hG.down y bG j hbG hjG r hr z bzG hzG hbzG
  · -- once
    intro r s s' hs hds hs' hds'
    obtain ⟨x, k⟩ := s
    obtain ⟨x', k'⟩ := s'
    have cross : ∀ {x x' : Nat} {k k' : Option Nat}, ¬ N x → N x' → GFrom G' 0 x → GFrom G' 0 x' →
        GDefSite G' r (x, k) → GDefSite G' r (x', k') → False := by
      intro x x' k k' hx hx' hs hs' hd hd'
      obtain ⟨b', hb', hrb'⟩ := site_defs hd'
      have hxG := X.reach0 hs
      rw [X.πold x hx] at hxG
      rcases X.oldSite hx hd with c | c
      · rcases X.nDef x' b' r hx' hb' hrb' with c2 | c2
        · exact X.mvGone r x k x' c2 hx hx' hxG (X.reach0 hs') c hd
        · obtain ⟨b, hb, hr⟩ := site_defs c
          exact c2.1 ⟨x, b, hb, hr⟩
      · have e := X.frOld r (x, k) (x', k') hx c hd hd'
        have e1 : x' = x := congrArg Prod.fst e
        rw [e1] at hx'
        exact hx hx'
    by_cases hx : N x
    · by_cases hx' : N x'
      · exact X.nUniq r (x, k) (x', k') hx hx' hds hds'
      · exact (cross hx' hx hs' hs hds' hds).elim
    · by_cases hx' : N x'
      · exact (cross hx hx' hs hs' hds hds').elim
      · have hxG := X.reach0 hs
        have hxG' := X.reach0 hs'
        rw [X.πold x hx] at hxG
        rw [X.πold x' hx'] at hxG'
        rcases X.oldSite hx hds with c | c
        · rcases X.oldSite hx' hds' with c' | c'
          · exact hG.once r (x, k) (x', k') hxG c hxG' c'
          · exact X.frOld r (x', k') (x, k) hx' c' hds' hds
        · exact (X.frOld r (x, k) (x', k') hx c hds hds').symm
  · -- reads
    intro x b i r hx hb hr
    left
    have hxG := X.reach0 hx
    by_cases hxN : N x
    · exact X.nRd x b i r hxN hb hxG hr
    · rw [X.πold x hxN] at hxG
      rcases X.oldRead x b i r hxN hb hr with c | ⟨_, c⟩ | ⟨bG, i0, hbG, hrG, _⟩
      · exact ⟨x, b, hb, take_defs c⟩
      · exact c
      · rcases hG.reads x bG i0 r hxG hbG hrG with c | c
        · exact X.defsKeep r c
        · exact c.elim

end ext

#print axioms gInv_ext
#print axioms GExt.av
#print axioms GExt.dom
#print axioms gDom_step

end Formalization.SkaModel.Total
