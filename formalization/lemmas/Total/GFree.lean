import lemmas.Total.GAvail
import lemmas.Total.GSwap

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The path clauses when a chain with a cold exit is put behind `last` (track TOT, run twenty-four, task 1)

The free path of `+soft-emit` (kinds `%call` and `%tail`), as a step on block graphs.  Before the step the head
block `h` of the call ends with ops `X` that stand for what the tries will define; it hops to the block of the
bond `o`, which hops to `last` (`l`), which hops to the block of the call `p`.  After the step the head has lost
`X`, `l` hops to `first`, and there are new blocks at the labels from `L0` up: the chain of the tries, which goes
on to `p` or falls to the cold blocks, and the cold blocks, which go on to old blocks of a set `Xo` (the blocks
at and below `out`), or nowhere.

`gInv_free`: the four path clauses of the graph before give those of the graph behind, from LOCAL facts of the
new blocks (`FreeExt`).  The clause `first` goes through the local form of `GAvail.lean`: the caller gives the
registers `A2 x` that are available at each new block `x`; at an old block the registers of the graph before are
available, without those of `X` at `o` and `l`, and without those of a set `Sx` (the registers that the cold
path does not define) at the blocks of `Xo`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-- Some block reads `r`. -/
def GRead (G : BG) (r : Nat) : Prop := ∃ k b i, G k = some b ∧ ReadAt b i r

/-- The last jump of a reach. -/
theorem gFrom_last {G : BG} {x z : Nat} (h : GFrom G x z) :
    x = z ∨ ∃ y b j, GFrom G x y ∧ G y = some b ∧ j ∈ getJmps b.fin ∧ j.there = z := by
  induction h with
  | refl x => exact Or.inl rfl
  | @step x z b j hb hj hrest ih =>
    right
    rcases ih with e | ⟨y, b', j', hy, hb', hj', e⟩
    · exact ⟨x, b, j, GFrom.refl x, hb, hj, e⟩
    · exact ⟨y, b', j', GFrom.step hb hj hy, hb', hj', e⟩

theorem hop_jmp {t j : Jmp} (h : j ∈ getJmps (Termin.hop t)) : j = t := by
  simpa [getJmps] using h

/-- A block without an op that hops without an argument reads nothing. -/
theorem noread_hop {t i r : Nat} (h : ReadAt ⟨[], [], Termin.hop ⟨[], t⟩⟩ i r) : False := by
  rcases h with h | ⟨_, h⟩
  · simp at h
  · have h' : r ∈ ([] : List (Option Nat)).filterMap id := h
    simp at h'

/-- **The local facts of the step** (see the head of the file). -/
structure FreeExt (G G' : BG) (h o l p L0 first : Nat) (body X bo : List Pole)
    (Xo Sx : Nat → Prop) (A2 : Nat → Nat → Prop) : Prop where
  /-- the head, the block of the bond and `last` before the step -/
  hh : G h = some ⟨[], body ++ X, Termin.hop ⟨[], o⟩⟩
  ho : G o = some ⟨[], bo, Termin.hop ⟨[], l⟩⟩
  hl : G l = some ⟨[], [], Termin.hop ⟨[], p⟩⟩
  /-- only the head jumps to the block of the bond, only that block to `last` -/
  predO : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there = o → x = h
  predL : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there = l → x = o
  ne : h ≠ o ∧ h ≠ l ∧ o ≠ l ∧ o ≠ 0 ∧ l ≠ 0
  lt : h < L0 ∧ o < L0 ∧ l < L0 ∧ p < L0 ∧ 0 < L0
  /-- the labels from `L0` up are new, and the old blocks jump to old labels -/
  fresh : ∀ x, L0 ≤ x → G x = none
  closed : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there < L0
  /-- behind the step: the old blocks but the head and `last` are as they were -/
  old : ∀ x, x < L0 → x ≠ h → x ≠ l → G' x = G x
  hh' : G' h = some ⟨[], body, Termin.hop ⟨[], o⟩⟩
  hl' : G' l = some ⟨[], [], Termin.hop ⟨[], first⟩⟩
  hf : L0 ≤ first
  /-- `Xo`: old blocks, closed under the jumps, reached from `p`, none of the three; they read no register of
  `Sx` -/
  xoC : ∀ x b j, Xo x → G x = some b → j ∈ getJmps b.fin → Xo j.there
  xoN : ∀ x, Xo x → x < L0 ∧ x ≠ h ∧ x ≠ o ∧ x ≠ l
  xoP : ∀ x, Xo x → GFrom G p x
  xoR : ∀ x b i r, Xo x → G x = some b → ReadAt b i r → ¬ Sx r
  /-- the block of the bond reads no register that `X` defines -/
  oR : ∀ i r, ReadAt ⟨[], bo, Termin.hop ⟨[], l⟩⟩ i r → r ∉ X.filterMap aliasDst
  /-- a new block jumps to a new block, to `p`, or into `Xo` -/
  nJ : ∀ x b j, L0 ≤ x → G' x = some b → j ∈ getJmps b.fin → L0 ≤ j.there ∨ j.there = p ∨ Xo j.there
  /-- what is available at `first` was available at `last` and is not defined by `X` -/
  nFirst : ∀ r, A2 first r → avOf G 0 l r ∧ r ∉ X.filterMap aliasDst
  /-- the three kinds of jumps of a new block -/
  nE : ∀ x b j, L0 ≤ x → G' x = some b → j ∈ getJmps b.fin → L0 ≤ j.there →
    ∀ r, A2 j.there r → A2 x r ∨ r ∈ blockDefs b
  nP : ∀ x b j, L0 ≤ x → G' x = some b → j ∈ getJmps b.fin → j.there = p → GFrom G 0 l →
    ∀ r, avOf G 0 l r → A2 x r ∨ r ∈ blockDefs b
  nX : ∀ x b j, L0 ≤ x → G' x = some b → j ∈ getJmps b.fin → Xo j.there → GFrom G 0 l →
    ∀ r, avOf G 0 j.there r → ¬ Sx r → A2 x r ∨ r ∈ blockDefs b
  /-- the reads of a new block -/
  nR : ∀ x b i r, L0 ≤ x → G' x = some b → GFrom G 0 l → ReadAt b i r → GDefd G' r →
    r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst ∨ A2 x r
  nRd : ∀ x b i r, L0 ≤ x → G' x = some b → GFrom G 0 l → ReadAt b i r → GDefd G' r
  /-- the registers that `X` defined have a definition behind the step -/
  defsKeep : ∀ r ∈ X.filterMap aliasDst, GDefd G' r
  /-- a new block defines a register of `X` or one that no old block defines or reads -/
  nDef : ∀ x b r, L0 ≤ x → G' x = some b → r ∈ blockDefs b →
    r ∈ X.filterMap aliasDst ∨ (¬ GDefd G r ∧ ¬ GRead G r)
  nUniq : ∀ r s s', L0 ≤ s.1 → L0 ≤ s'.1 → GDefSite G' r s → GDefSite G' r s' → s = s'
  /-- the parameters of the new blocks and the arguments of their jumps -/
  nPar : ∀ z bz r, L0 ≤ z → G' z = some bz → r ∈ bz.par →
    ∀ y b j, G y = some b → j ∈ getJmps b.fin → some r ∉ j.args
  nArgN : ∀ y b j r z bz, L0 ≤ y → G' y = some b → j ∈ getJmps b.fin → some r ∈ j.args → L0 ≤ z →
    G' z = some bz → r ∉ bz.par
  nArgO : ∀ y b j r z bz, L0 ≤ y → G' y = some b → j ∈ getJmps b.fin → some r ∈ j.args → GFrom G p z →
    G z = some bz → r ∉ bz.par

section free

variable {G G' : BG} {h o l p L0 first : Nat} {body X bo : List Pole} {Xo Sx : Nat → Prop} {A2 : Nat → Nat → Prop}

/-- **Reach behind the step, read before it.** -/
theorem FreeExt.reach (F : FreeExt G G' h o l p L0 first body X bo Xo Sx A2) {x z : Nat} (hf : GFrom G' x z) :
    (x < L0 → z < L0 → GFrom G x z) ∧ (L0 ≤ x → z < L0 → GFrom G p z) ∧ (x < L0 → L0 ≤ z → GFrom G x l) := by
  induction hf with
  | refl x =>
    exact ⟨fun _ _ => GFrom.refl x, fun h1 h2 => absurd h2 (Nat.not_lt.mpr h1),
      fun h1 h2 => absurd h1 (Nat.not_lt.mpr h2)⟩
  | @step x z b j hb hj hrest ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    by_cases hx : x < L0
    · by_cases hxl : x = l
      · rw [hxl, F.hl'] at hb
        cases hb
        have ej := hop_jmp hj
        subst ej
        refine ⟨fun _ hz => ?_, fun h1 => absurd hx (Nat.not_lt.mpr h1), fun _ _ => ?_⟩
        · rw [hxl]; exact GFrom.step F.hl (hop_mem_jmps _) (ih2 F.hf hz)
        · rw [hxl]; exact GFrom.refl _
      · by_cases hxh : x = h
        · rw [hxh, F.hh'] at hb
          cases hb
          have ej := hop_jmp hj
          subst ej
          refine ⟨fun _ hz => ?_, fun h1 => absurd hx (Nat.not_lt.mpr h1), fun _ hz => ?_⟩
          · rw [hxh]; exact GFrom.step F.hh (hop_mem_jmps _) (ih1 F.lt.2.1 hz)
          · rw [hxh]; exact GFrom.step F.hh (hop_mem_jmps _) (ih3 F.lt.2.1 hz)
        · rw [F.old x hx hxh hxl] at hb
          have hjt := F.closed x b j hb hj
          exact ⟨fun _ hz => GFrom.step hb hj (ih1 hjt hz), fun h1 => absurd hx (Nat.not_lt.mpr h1),
            fun _ hz => GFrom.step hb hj (ih3 hjt hz)⟩
    · have hx' : L0 ≤ x := Nat.le_of_not_lt hx
      refine ⟨fun h1 => absurd h1 hx, fun _ hz => ?_, fun h1 => absurd h1 hx⟩
      rcases F.nJ x b j hx' hb hj with c | c | c
      · exact ih2 c hz
      · have := ih1 (by rw [c]; exact F.lt.2.2.2.1) hz
        rw [c] at this
        exact this
      · exact (F.xoP _ c).trans (ih1 (F.xoN _ c).1 hz)

/-- **An old block behind the step and its block before.** -/
theorem FreeExt.oldBlk (F : FreeExt G G' h o l p L0 first body X bo Xo Sx A2) {x : Nat} {b' : Blob}
    (hx : x < L0) (hb' : G' x = some b') :
    ∃ b, G x = some b ∧ b.par = b'.par ∧ (∀ r ∈ blockDefs b', r ∈ blockDefs b) ∧
      (∀ i r, ReadAt b' i r → ReadAt b i r ∧
        (b.body.take i).filterMap aliasDst = (b'.body.take i).filterMap aliasDst) ∧
      (∀ (i : Nat) (op : Pole), b'.body[i]? = some op → b.body[i]? = some op) := by
  by_cases hxl : x = l
  · rw [hxl, F.hl'] at hb'
    cases hb'
    rw [hxl]
    exact ⟨_, F.hl, rfl, fun r hr => hr, fun i r hr => (noread_hop hr).elim, fun i op hop => by
      have hop : ([] : List Pole)[i]? = some op := hop
      simp at hop⟩
  · by_cases hxh : x = h
    · rw [hxh, F.hh'] at hb'
      cases hb'
      rw [hxh]
      have idx : ∀ i op, body[i]? = some op → i < body.length := by
        intro i op hop
        rcases Nat.lt_or_ge i body.length with c | c
        · exact c
        · rw [List.getElem?_eq_none c] at hop; cases hop
      refine ⟨_, F.hh, rfl, fun r hr => ?_, fun i r hr => ?_, fun i op hop => ?_⟩
      · have hr : r ∈ ([] : List Nat) ++ body.filterMap aliasDst := hr
        show r ∈ ([] : List Nat) ++ (body ++ X).filterMap aliasDst
        rw [List.nil_append] at hr ⊢
        rw [List.filterMap_append]
        exact List.mem_append_left _ hr
      · rcases readAt_inv hr with ⟨op, hop, hro⟩ | ⟨_, hfin⟩
        · have hop : body[i]? = some op := hop
          have hi := idx i op hop
          refine ⟨readAt_body (b := ⟨[], body ++ X, Termin.hop ⟨[], o⟩⟩) (i := i) (op := op) (by
            show (body ++ X)[i]? = some op
            rw [List.getElem?_append_left hi]; exact hop) hro, ?_⟩
          show ((body ++ X).take i).filterMap aliasDst = (body.take i).filterMap aliasDst
          rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
        · have h' : r ∈ ([] : List (Option Nat)).filterMap id := hfin
          simp at h'
      · have hop : body[i]? = some op := hop
        show (body ++ X)[i]? = some op
        rw [List.getElem?_append_left (idx i op hop)]; exact hop
    · rw [F.old x hx hxh hxl] at hb'
      exact ⟨b', hb', rfl, fun r hr => hr, fun i r hr => ⟨hr, rfl⟩, fun i op hop => hop⟩

/-- A register with a definition behind the step that an old block read had one before. -/
theorem FreeExt.defdOld (F : FreeExt G G' h o l p L0 first body X bo Xo Sx A2) {r : Nat} (hd : GDefd G' r)
    (hr : GRead G r) : GDefd G r := by
  obtain ⟨k, b', hb', hrb⟩ := hd
  by_cases hk : k < L0
  · obtain ⟨b, hb, _, hdf, _⟩ := F.oldBlk hk hb'
    exact ⟨k, b, hb, hdf r hrb⟩
  · rcases F.nDef k b' r (Nat.le_of_not_lt hk) hb' hrb with c | c
    · exact ⟨h, _, F.hh, by
        show r ∈ ([] : List Nat) ++ (body ++ X).filterMap aliasDst
        rw [List.nil_append, List.filterMap_append]
        exact List.mem_append_right _ c⟩
    · exact absurd hr c.2

/-- A register with a definition before the step has one behind it. -/
theorem FreeExt.defdNew (F : FreeExt G G' h o l p L0 first body X bo Xo Sx A2) {r : Nat} (hd : GDefd G r) :
    GDefd G' r := by
  obtain ⟨k, b, hb, hrb⟩ := hd
  have hk : k < L0 := by
    rcases Nat.lt_or_ge k L0 with c | c
    · exact c
    · rw [F.fresh k c] at hb; cases hb
  by_cases hkl : k = l
  · rw [hkl, F.hl] at hb
    cases hb
    have : r ∈ ([] : List Nat) ++ ([] : List Pole).filterMap aliasDst := hrb
    simp at this
  · by_cases hkh : k = h
    · rw [hkh, F.hh] at hb
      cases hb
      have hrb : r ∈ ([] : List Nat) ++ (body ++ X).filterMap aliasDst := hrb
      rw [List.nil_append, List.filterMap_append] at hrb
      rcases List.mem_append.1 hrb with c | c
      · exact ⟨h, _, F.hh', by
          show r ∈ ([] : List Nat) ++ body.filterMap aliasDst
          rw [List.nil_append]; exact c⟩
      · exact F.defsKeep r c
    · exact ⟨k, b, by rw [F.old k hk hkh hkl]; exact hb, hrb⟩

/-- **What is available behind the step.** -/
def avFree (G : BG) (o l L0 : Nat) (X : List Pole) (Xo Sx : Nat → Prop) (A2 : Nat → Nat → Prop) (x r : Nat) : Prop :=
  (L0 ≤ x ∧ A2 x r) ∨
    (x < L0 ∧ avOf G 0 x r ∧ ((x = o ∨ x = l) → r ∉ X.filterMap aliasDst) ∧ (Xo x → ¬ Sx r))

theorem FreeExt.av (F : FreeExt G G' h o l p L0 first body X bo Xo Sx A2) (hG : GInv (fun _ => False) G 0) :
    AvOK G' 0 (avFree G o l L0 X Xo Sx A2) := by
  have hA := av_of_first hG.gFirst
  refine ⟨fun r hr => ?_, fun x b j hx hb hj r hr => ?_, fun x b i r hx hb hr hd => ?_⟩
  · rcases hr with ⟨h1, _⟩ | ⟨_, h2, _⟩
    · exact absurd F.lt.2.2.2.2 (Nat.not_lt.mpr h1)
    · exact hA.ent r h2
  · -- the jumps
    obtain ⟨R1, _, R3⟩ := F.reach hx
    by_cases hxL : x < L0
    · have hxG : GFrom G 0 x := R1 F.lt.2.2.2.2 hxL
      by_cases hxl : x = l
      · rw [hxl, F.hl'] at hb
        cases hb
        have ej := hop_jmp hj
        subst ej
        rcases hr with ⟨_, h2⟩ | ⟨h1, _⟩
        · obtain ⟨a1, a2⟩ := F.nFirst r h2
          exact Or.inl (Or.inr ⟨hxL, by rw [hxl]; exact a1, fun _ => a2,
            fun hX => absurd hxl (F.xoN x hX).2.2.2⟩)
        · exact absurd h1 (Nat.not_lt.mpr F.hf)
      · by_cases hxh : x = h
        · rw [hxh, F.hh'] at hb
          cases hb
          have ej := hop_jmp hj
          subst ej
          rcases hr with ⟨h1, _⟩ | ⟨_, a1, a2, _⟩
          · exact absurd F.lt.2.1 (Nat.not_lt.mpr h1)
          · have a2 := a2 (Or.inl rfl)
            rcases hA.edge h _ ⟨[], o⟩ (by rw [← hxh]; exact hxG) F.hh (hop_mem_jmps _) r a1 with c | c
            · exact Or.inl (Or.inr ⟨hxL, by rw [hxh]; exact c,
                fun e => e.elim (fun e => absurd (hxh.symm.trans e) F.ne.1)
                  (fun e => absurd (hxh.symm.trans e) F.ne.2.1),
                fun hX => absurd hxh (F.xoN x hX).2.1⟩)
            · right
              have c : r ∈ ([] : List Nat) ++ (body ++ X).filterMap aliasDst := c
              rw [List.nil_append, List.filterMap_append] at c
              show r ∈ ([] : List Nat) ++ body.filterMap aliasDst
              rw [List.nil_append]
              exact (List.mem_append.1 c).resolve_right a2
        · rw [F.old x hxL hxh hxl] at hb
          have hjt := F.closed x b j hb hj
          rcases hr with ⟨h1, _⟩ | ⟨_, a1, a2, a3⟩
          · exact absurd hjt (Nat.not_lt.mpr h1)
          · rcases hA.edge x b j hxG hb hj r a1 with c | c
            · refine Or.inl (Or.inr ⟨hxL, c, fun e => ?_, fun hX => a3 (F.xoC x b j hX hb hj)⟩)
              rcases e with e | e
              · rw [e, F.ho] at hb
                cases hb
                have ej := hop_jmp hj
                subst ej
                exact a2 (Or.inr rfl)
              · exact absurd e hxl
            · exact Or.inr c
    · have hxN : L0 ≤ x := Nat.le_of_not_lt hxL
      have hlG : GFrom G 0 l := R3 F.lt.2.2.2.2 hxN
      rcases F.nJ x b j hxN hb hj with c | c | c
      · rcases hr with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (F.nE x b j hxN hb hj c r h2).imp (fun a => Or.inl ⟨hxN, a⟩) id
        · exact absurd h1 (Nat.not_lt.mpr c)
      · rcases hr with ⟨h1, _⟩ | ⟨_, a1, _, _⟩
        · rw [c] at h1; exact absurd F.lt.2.2.2.1 (Nat.not_lt.mpr h1)
        · rw [c] at a1
          have a1l : avOf G 0 l r := by
            rcases hA.edge l _ ⟨[], p⟩ hlG F.hl (hop_mem_jmps _) r a1 with c' | c'
            · exact c'
            · have : r ∈ ([] : List Nat) ++ ([] : List Pole).filterMap aliasDst := c'
              simp at this
          exact (F.nP x b j hxN hb hj c hlG r a1l).imp (fun a => Or.inl ⟨hxN, a⟩) id
      · rcases hr with ⟨h1, _⟩ | ⟨_, a1, _, a3⟩
        · exact absurd (F.xoN _ c).1 (Nat.not_lt.mpr h1)
        · exact (F.nX x b j hxN hb hj c hlG r a1 (a3 c)).imp (fun a => Or.inl ⟨hxN, a⟩) id
  · -- the reads
    obtain ⟨R1, _, R3⟩ := F.reach hx
    by_cases hxL : x < L0
    · have hxG : GFrom G 0 x := R1 F.lt.2.2.2.2 hxL
      obtain ⟨bG, hbG, hpar, _, hrd, _⟩ := F.oldBlk hxL hb
      obtain ⟨hrG, htk⟩ := hrd i r hr
      have hdG : GDefd G r := F.defdOld hd ⟨x, bG, i, hbG, hrG⟩
      rcases hA.read x bG i r hxG hbG hrG hdG with c | c | c
      · exact Or.inl (by rw [← hpar]; exact c)
      · exact Or.inr (Or.inl (by rw [← htk]; exact c))
      · refine Or.inr (Or.inr (Or.inr ⟨hxL, c, fun e => ?_, fun hX => F.xoR x bG i r hX hbG hrG⟩))
        rcases e with e | e
        · rw [e, F.ho] at hbG
          cases hbG
          exact F.oR i r hrG
        · rw [e, F.hl'] at hb
          cases hb
          exact (noread_hop hr).elim
    · have hxN := Nat.le_of_not_lt hxL
      rcases F.nR x b i r hxN hb (R3 F.lt.2.2.2.2 hxN) hr hd with c | c | c
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inl ⟨hxN, c⟩))

/-- **The four path clauses behind the step.** -/
theorem gInv_free (F : FreeExt G G' h o l p L0 first body X bo Xo Sx A2) (hG : GInv (fun _ => False) G 0) :
    GInv (fun _ => False) G' 0 := by
  refine ⟨?_, first_of_av (F.av hG), ?_, ?_⟩
  · -- down
    intro y b j hb hj r hr z bz hz hbz
    by_cases hyL : y < L0
    · by_cases hyl : y = l
      · rw [hyl, F.hl'] at hb
        cases hb
        have ej := hop_jmp hj
        subst ej
        simp at hr
      · by_cases hyh : y = h
        · rw [hyh, F.hh'] at hb
          cases hb
          have ej := hop_jmp hj
          subst ej
          simp at hr
        · rw [F.old y hyL hyh hyl] at hb
          by_cases hzL : z < L0
          · obtain ⟨bzG, hbzG, hpar, _⟩ := F.oldBlk hzL hbz
            rw [← hpar]
            exact hG.down y b j hb hj r hr z bzG ((F.reach hz).1 (F.closed y b j hb hj) hzL) hbzG
          · exact fun hm => F.nPar z bz r (Nat.le_of_not_lt hzL) hbz hm y b j hb hj hr
    · have hyN := Nat.le_of_not_lt hyL
      by_cases hzL : z < L0
      · obtain ⟨bzG, hbzG, hpar, _⟩ := F.oldBlk hzL hbz
        rw [← hpar]
        have hpz : GFrom G p z := by
          obtain ⟨R1, R2, _⟩ := F.reach hz
          rcases F.nJ y b j hyN hb hj with c | c | c
          · exact R2 c hzL
          · have := R1 (by rw [c]; exact F.lt.2.2.2.1) hzL
            rw [c] at this
            exact this
          · exact (F.xoP _ c).trans (R1 (F.xoN _ c).1 hzL)
        exact F.nArgO y b j r z bzG hyN hb hj hr hpz hbzG
      · exact F.nArgN y b j r z bz hyN hb hj hr (Nat.le_of_not_lt hzL) hbz
  · -- once
    intro r s s' hs hds hs' hds'
    obtain ⟨x, k⟩ := s
    obtain ⟨x', k'⟩ := s'
    have oldSite : ∀ {x : Nat} {k : Option Nat}, x < L0 → GDefSite G' r (x, k) → GDefSite G r (x, k) := by
      intro x k hx hd
      cases k with
      | none =>
        obtain ⟨b', hb', hr⟩ := hd
        obtain ⟨b, hb, hpar, _⟩ := F.oldBlk hx hb'
        exact ⟨b, hb, by rw [hpar]; exact hr⟩
      | some i =>
        obtain ⟨b', op, hb', hop, hdst⟩ := hd
        obtain ⟨b, hb, _, _, _, hidx⟩ := F.oldBlk hx hb'
        exact ⟨b, op, hb, hidx i op hop, hdst⟩
    have cross : ∀ {x x' : Nat} {k k' : Option Nat}, x < L0 → L0 ≤ x' → GFrom G' 0 x → GFrom G' 0 x' →
        GDefSite G' r (x, k) → GDefSite G' r (x', k') → False := by
      intro x x' k k' hx hx' hs hs' hd hd'
      have hdG := oldSite hx hd
      obtain ⟨b', hb', hrb'⟩ := site_defs hd'
      rcases F.nDef x' b' r hx' hb' hrb' with c | c
      · obtain ⟨op, hop, hdst⟩ := List.mem_filterMap.1 c
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hop
        have hlG : GFrom G 0 l := (F.reach hs').2.2 F.lt.2.2.2.2 hx'
        have hoG : GFrom G 0 o := by
          rcases gFrom_last hlG with e | ⟨y, b, j, hy, hb, hj, e⟩
          · exact absurd e.symm F.ne.2.2.2.2
          · rw [← F.predL y b j hb hj e]; exact hy
        have hhG : GFrom G 0 h := by
          rcases gFrom_last hoG with e | ⟨y, b, j, hy, hb, hj, e⟩
          · exact absurd e.symm F.ne.2.2.2.1
          · rw [← F.predO y b j hb hj e]; exact hy
        have hsite : GDefSite G r (h, some (body.length + i)) :=
          ⟨_, op, F.hh, by
            show (body ++ X)[body.length + i]? = some op
            rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact hi, hdst⟩
        have e := hG.once r (x, k) (h, some (body.length + i)) ((F.reach hs).1 F.lt.2.2.2.2 hx) hdG hhG hsite
        have e1 : x = h := congrArg Prod.fst e
        have e2 : k = some (body.length + i) := congrArg Prod.snd e
        rw [e1, e2] at hd
        obtain ⟨b2, op2, hb2, hop2, _⟩ := hd
        rw [F.hh'] at hb2
        cases hb2
        have hop2 : body[body.length + i]? = some op2 := hop2
        rw [List.getElem?_eq_none (Nat.le_add_right _ _)] at hop2
        cases hop2
      · obtain ⟨b, hb, hr⟩ := site_defs hdG
        exact c.1 ⟨x, b, hb, hr⟩
    by_cases hx : x < L0
    · by_cases hx' : x' < L0
      · exact hG.once r (x, k) (x', k') ((F.reach hs).1 F.lt.2.2.2.2 hx) (oldSite hx hds)
          ((F.reach hs').1 F.lt.2.2.2.2 hx') (oldSite hx' hds')
      · exact (cross hx (Nat.le_of_not_lt hx') hs hs' hds hds').elim
    · by_cases hx' : x' < L0
      · exact (cross hx' (Nat.le_of_not_lt hx) hs' hs hds' hds).elim
      · exact F.nUniq r (x, k) (x', k') (Nat.le_of_not_lt hx) (Nat.le_of_not_lt hx') hds hds'
  · -- reads
    intro x b i r hx hb hr
    left
    by_cases hxL : x < L0
    · obtain ⟨bG, hbG, _, _, hrd, _⟩ := F.oldBlk hxL hb
      rcases hG.reads x bG i r ((F.reach hx).1 F.lt.2.2.2.2 hxL) hbG (hrd i r hr).1 with c | c
      · exact F.defdNew c
      · exact c.elim
    · exact F.nRd x b i r (Nat.le_of_not_lt hxL) hb
        ((F.reach hx).2.2 F.lt.2.2.2.2 (Nat.le_of_not_lt hxL)) hr

end free

#print axioms gInv_free

end Formalization.SkaModel.Total
