import lemmas.RunS.RunVwRide

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What the view needs of a gate (track V, run four, 2026-12-23)

A gate (`+kern`, the collapse, `+mede`, `+lerf`; later `+split`, `+into`, `+copy`) puts ops in front of blocks
and files records at calls.  The walks (`Wk`, `WkS`, `WkM`) say what those ops DEFINE (`dfs`) and what they
compute (`sem`).  The view clauses need two facts more, both syntactic, with `S` the SOURCE registers of the
gate (`+kern`, the collapse: the register `r` handed back; `+mede`: none):

* **(READ)**: an op of a front, read through the proxies of the state behind, reads a register of `S` or the
  destination of an op in front of it in the same front (`RdOps`); the source of a record filed at a call is,
  through the proxies, of `S`, or the destination of an op of the front of the HEAD block of the call (`+mede`
  at a soft label: the immediate goes in front of the head, Hoon `+crash-need`, branch `%&`).
* **(COVER)**: every register of a request at a block is of `S` or is defined by the front of the block; every
  register of a request at a soft label of a call is of `S` or a register of the need of a record filed at
  the call.  ("or of `S`": the collapse at `%this` with the source as the request's own register puts no op,
  Hoon `?: =(r r.ned-sure) gen`; `+crash-need` does not fill the register that holds the atom.)

`FrontV S C D s s'` states both on the two states (`C x ρ`: `ρ` is a register of a request at the block `x`;
`D o ρ`: of a request at a soft label of the call `o`), without naming the ops: the front of a block and the
records of a call are fixed by the two states.  The facts are owed by the gates (track W); the consumer
(`VwN.ofFront`, from `FrontV` to the three clauses) is the kit's.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-- **(READ) of a list of ops**: each reads a register of `S`, or the destination of an op in front of it. -/
def RdOps (S : Nat → Prop) (K : List Pole) : Prop :=
  ∀ i op ρ, K[i]? = some op → ρ ∈ aliasReads op → S ρ ∨ ρ ∈ (K.take i).filterMap aliasDst

theorem RdOps.nil (S : Nat → Prop) : RdOps S [] := fun i op ρ h => by simp at h

/-- **(READ) and (COVER) of a step that puts ops in front of blocks and files records at calls**, from the state
`s` to `s'`, with the sources `S`, the registers `C x` of the requests at the block `x` and the registers `D o`
of the requests at the soft labels of the call `o`. -/
structure FrontV (S : Nat → Prop) (C D : Nat → Nat → Prop) (s s' : GenSf TM) : Prop where
  /-- a block keeps its parameters and its end and gets a front that reads `S` or itself, and covers `C` -/
  blk : ∀ x b, HoonMap.get s.g.blocks x = some b → ∃ K,
    HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ ∧
    RdOps S (K.map (renPole (unproxy s'.g.cond))) ∧ ∀ ρ, C x ρ → S ρ ∨ ρ ∈ K.filterMap aliasDst
  /-- no new block -/
  new : ∀ x, HoonMap.get s.g.blocks x = none → HoonMap.get s'.g.blocks x = none
  /-- a call gets records in front of its requests; the source of a new record is of `S` or defined by the front
  of the head block of the call; the records cover `D` -/
  req : ∀ o e, HoonMap.get s.soft o = some e → ∃ R,
    HoonMap.get s'.soft o = some { e with req := R ++ e.req } ∧
    (∀ y ∈ R, S (unproxy s'.g.cond y.1) ∨ ∃ b K, HoonMap.get s.g.blocks e.head = some b ∧
      HoonMap.get s'.g.blocks e.head = some ⟨b.par, K ++ b.body, b.fin⟩ ∧ y.1 ∈ K.filterMap aliasDst) ∧
    ∀ ρ, D o ρ → S ρ ∨ ∃ y ∈ R, ρ ∈ flattenNeed y.2.1

/-- A step that puts nothing. -/
theorem FrontV.none (S : Nat → Prop) (s : GenSf TM) : FrontV S (fun _ _ => False) (fun _ _ => False) s s :=
  ⟨fun x b hb => ⟨[], by rw [hb]; rfl, RdOps.nil S, fun ρ h => h.elim⟩, fun x h => h,
    fun o e he => ⟨[], by rw [he]; rfl, fun y hy => (by cases hy), fun ρ h => h.elim⟩⟩

/-- More requests named, the same facts: `C` and `D` may shrink. -/
theorem FrontV.mono {S : Nat → Prop} {C D C' D' : Nat → Nat → Prop} {s s' : GenSf TM} (h : FrontV S C D s s')
    (hC : ∀ x ρ, C' x ρ → C x ρ) (hD : ∀ o ρ, D' o ρ → D o ρ) : FrontV S C' D' s s' :=
  ⟨fun x b hb => by
      obtain ⟨K, h1, h2, h3⟩ := h.blk x b hb
      exact ⟨K, h1, h2, fun ρ hρ => h3 ρ (hC x ρ hρ)⟩,
    h.new,
    fun o e he => by
      obtain ⟨R, h1, h2, h3⟩ := h.req o e he
      exact ⟨R, h1, h2, fun ρ hρ => h3 ρ (hD o ρ hρ)⟩⟩

/-! ## 2. `Live.grow` up to the sources -/

/-- **(K-GROW) up to `N`**: as `Live.grow`, and a block behind may fail to define a register that the block
before defined when the register is of `N`, or is not live behind at that block (a definition that moved to a
block below: `+lerf` at an entry at a soft label). -/
theorem Live.growN {G G' : BG} (N : Nat → Prop)
    (h : ∀ k b', G' k = some b' → ∃ b, G k = some b ∧
      (∀ j ∈ getJmps b'.fin, ∃ j0 ∈ getJmps b.fin, j0.there = j.there) ∧
      (∀ r ∈ blockDefs b, r ∈ blockDefs b' ∨ N r ∨ ¬ Live G' k r) ∧
      ∀ i r, ReadAt b' i r → N r ∨ r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst ∨
        ∃ i0, ReadAt b i0 r ∧ (r ∈ b.par → r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst) ∧
          (r ∈ (b.body.take i0).filterMap aliasDst → r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst))
    {k r : Nat} (hl : Live G' k r) : Live G k r ∨ N r := by
  have hS : Scope G' (fun k r => (Live G k r ∨ N r) ∧ Live G' k r) := by
    refine ⟨fun o b' j hb' hj r hr => ?_, fun o b' i r hb' hr => ?_⟩
    · obtain ⟨b, hb, hjm, hd, _⟩ := h o b' hb'
      by_cases hd' : r ∈ blockDefs b'
      · exact Or.inr hd'
      · have hl' : Live G' o r := Live.edge hb' hj hr.2 hd'
        refine Or.inl ⟨?_, hl'⟩
        rcases hr.1 with hl0 | hn
        · obtain ⟨j0, hj0, e⟩ := hjm j hj
          rcases (Live.scope G).edge o b j0 hb hj0 r (by rw [e]; exact hl0) with h1 | h1
          · exact Or.inl h1
          · rcases hd r h1 with h2 | h2 | h2
            · exact absurd h2 hd'
            · exact Or.inr h2
            · exact absurd hl' h2
        · exact Or.inr hn
    · obtain ⟨b, hb, _, _, hrd⟩ := h o b' hb'
      by_cases hp' : r ∈ b'.par
      · exact Or.inr (Or.inl hp')
      · by_cases hd' : r ∈ (b'.body.take i).filterMap aliasDst
        · exact Or.inr (Or.inr hd')
        · have hl' : Live G' o r := Live.read hb' hr hp' hd'
          refine Or.inl ⟨?_, hl'⟩
          rcases hrd i r hr with hn | hp | hd | ⟨i0, hr0, hp0, hd0⟩
          · exact Or.inr hn
          · exact absurd hp hp'
          · exact absurd hd hd'
          · rcases (Live.scope G).read o b i0 r hb hr0 with h1 | h1 | h1
            · exact Or.inl h1
            · exact (hp0 h1).elim (fun x => absurd x hp') (fun x => absurd x hd')
            · exact (hd0 h1).elim (fun x => absurd x hp') (fun x => absurd x hd')
  exact (Live.le hS hl).1

/-! ## 3. Lists: places in an append -/

theorem getElem?_lt {α : Type} {X : List α} {i : Nat} {a : α} (h : X[i]? = some a) : i < X.length := by
  rcases Nat.lt_or_ge i X.length with h1 | h1
  · exact h1
  · rw [List.getElem?_eq_none h1] at h; cases h

theorem getElem?_appL {α : Type} {X Y : List α} {i : Nat} {a : α} (h : X[i]? = some a) :
    (X ++ Y)[i]? = some a := by
  rw [List.getElem?_append_left (getElem?_lt h)]; exact h

theorem getElem?_appR {α : Type} {X Y : List α} {m : Nat} {a : α} (h : Y[m]? = some a) :
    (X ++ Y)[X.length + m]? = some a := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h

theorem getElem?_app {α : Type} {X Y : List α} {i : Nat} {a : α} (h : (X ++ Y)[i]? = some a) :
    X[i]? = some a ∨ ∃ m, i = X.length + m ∧ Y[m]? = some a := by
  rcases Nat.lt_or_ge i X.length with hi | hi
  · rw [List.getElem?_append_left hi] at h; exact Or.inl h
  · rw [List.getElem?_append_right hi] at h; exact Or.inr ⟨i - X.length, by omega, h⟩

theorem mem_dst {X : List Pole} {r : Nat} :
    r ∈ X.filterMap aliasDst ↔ ∃ (m : Nat) (op : Pole), X[m]? = some op ∧ aliasDst op = some r := by
  constructor
  · intro h
    obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hop
    exact ⟨m, op, hm, hd⟩
  · rintro ⟨m, op, hm, hd⟩
    exact List.mem_filterMap.2 ⟨op, List.mem_of_getElem? hm, hd⟩

theorem mem_dst_take {L : List Pole} {i r : Nat} :
    r ∈ (L.take i).filterMap aliasDst ↔ ∃ (j : Nat) (op : Pole), j < i ∧ L[j]? = some op ∧ aliasDst op = some r := by
  rw [mem_dst]
  constructor
  · rintro ⟨j, op, hj, hd⟩
    rw [List.getElem?_take] at hj
    by_cases hji : j < i
    · rw [if_pos hji] at hj; exact ⟨j, op, hji, hj, hd⟩
    · rw [if_neg hji] at hj; cases hj
  · rintro ⟨j, op, hji, hj, hd⟩
    exact ⟨j, op, by rw [List.getElem?_take, if_pos hji]; exact hj, hd⟩

/-! ## 4. The two blocks of a gate -/

/-- **The block hypotheses of `Live.growN` for the blocks of a gate.**  Before: the fills `P`, the middle `M`,
the guards `Cb` of the requests (they define nothing), the end `Qb`.  Behind: the fills `P'` (they read nothing),
the front `K` of the gate (READ: `RdOps N K`), the same middle, the guards `Ca` (each reads a register of `N`,
a destination of `K`, or what a guard before read), the end `Qa` (reads nothing).  (COVER): a destination of `P`
is of `N` or a destination of `P'` or of `K`; a destination of `Qb` is of `N` or a destination of `P'`, `K` or
`Qa`. -/
theorem blk_gate (N : Nat → Prop) {par : List Nat} {P P' K M Cb Ca Qb Qa : List Pole} {fin : Termin}
    (hP' : ∀ op ∈ P', aliasReads op = []) (hQa : ∀ op ∈ Qa, aliasReads op = [])
    (hCb : ∀ op ∈ Cb, aliasDst op = none)
    (hK : RdOps N K)
    (hP : ∀ r ∈ P.filterMap aliasDst, N r ∨ r ∈ P'.filterMap aliasDst ∨ r ∈ K.filterMap aliasDst)
    (hC : ∀ op ∈ Ca, ∀ r ∈ aliasReads op, N r ∨ r ∈ K.filterMap aliasDst ∨ ∃ op0 ∈ Cb, r ∈ aliasReads op0)
    (hQ : ∀ r ∈ Qb.filterMap aliasDst, N r ∨ r ∈ P'.filterMap aliasDst ∨ r ∈ K.filterMap aliasDst ∨
      r ∈ Qa.filterMap aliasDst) :
    (∀ r ∈ blockDefs ⟨par, P ++ M ++ Cb ++ Qb, fin⟩,
      r ∈ blockDefs ⟨par, P' ++ K ++ M ++ Ca ++ Qa, fin⟩ ∨ N r) ∧
    ∀ i r, ReadAt ⟨par, P' ++ K ++ M ++ Ca ++ Qa, fin⟩ i r → N r ∨
      r ∈ ((P' ++ K ++ M ++ Ca ++ Qa).take i).filterMap aliasDst ∨
      ∃ i0, ReadAt ⟨par, P ++ M ++ Cb ++ Qb, fin⟩ i0 r ∧
        (r ∈ ((P ++ M ++ Cb ++ Qb).take i0).filterMap aliasDst →
          r ∈ ((P' ++ K ++ M ++ Ca ++ Qa).take i).filterMap aliasDst) := by
  have hL : (P ++ M ++ Cb ++ Qb).length = P.length + M.length + Cb.length + Qb.length := by
    simp only [List.length_append]
  have hL' : (P' ++ K ++ M ++ Ca ++ Qa).length =
      P'.length + K.length + M.length + Ca.length + Qa.length := by
    simp only [List.length_append]
  -- a definition in front before is a definition in front behind
  have tr : ∀ (r : Nat), ¬ N r → ∀ i0 i : Nat, P'.length + K.length ≤ i →
      (∀ m1, P.length + m1 < i0 → m1 < M.length → P'.length + K.length + m1 < i) →
      (i0 ≤ P.length + M.length + Cb.length ∨ i = (P' ++ K ++ M ++ Ca ++ Qa).length) →
      r ∈ ((P ++ M ++ Cb ++ Qb).take i0).filterMap aliasDst →
      r ∈ ((P' ++ K ++ M ++ Ca ++ Qa).take i).filterMap aliasDst := by
    intro r hn i0 i c1 c2 c3 hd
    obtain ⟨j, op, hj, hop, hdst⟩ := mem_dst_take.1 hd
    have inP' : r ∈ P'.filterMap aliasDst → r ∈ ((P' ++ K ++ M ++ Ca ++ Qa).take i).filterMap aliasDst := by
      intro h
      obtain ⟨m, op', hm, hd'⟩ := mem_dst.1 h
      exact mem_dst_take.2 ⟨m, op', by have := getElem?_lt hm; omega,
        getElem?_appL (getElem?_appL (getElem?_appL (getElem?_appL hm))), hd'⟩
    have inK : r ∈ K.filterMap aliasDst → r ∈ ((P' ++ K ++ M ++ Ca ++ Qa).take i).filterMap aliasDst := by
      intro h
      obtain ⟨m, op', hm, hd'⟩ := mem_dst.1 h
      exact mem_dst_take.2 ⟨P'.length + m, op', by have := getElem?_lt hm; omega,
        getElem?_appL (getElem?_appL (getElem?_appL (getElem?_appR hm))), hd'⟩
    rcases getElem?_app hop with h1 | ⟨q, hq, hQb⟩
    · rcases getElem?_app h1 with h2 | ⟨c, hc, hCc⟩
      · rcases getElem?_app h2 with h3 | ⟨m1, hm1, hM⟩
        · rcases hP r (mem_dst.2 ⟨j, op, h3, hdst⟩) with h | h | h
          · exact absurd h hn
          · exact inP' h
          · exact inK h
        · have hlt := getElem?_lt hM
          refine mem_dst_take.2 ⟨(P' ++ K).length + m1, op, ?_,
            getElem?_appL (getElem?_appL (getElem?_appR hM)), hdst⟩
          have := c2 m1 (by omega) hlt
          simp only [List.length_append]; omega
      · rw [hCb op (List.mem_of_getElem? hCc)] at hdst; cases hdst
    · rcases hQ r (mem_dst.2 ⟨q, op, hQb, hdst⟩) with h | h | h | h
      · exact absurd h hn
      · exact inP' h
      · exact inK h
      · obtain ⟨m, op', hm, hd'⟩ := mem_dst.1 h
        have hlt := getElem?_lt hm
        have hi : i = (P' ++ K ++ M ++ Ca ++ Qa).length := by
          rcases c3 with h' | h'
          · simp only [List.length_append] at hq; omega
          · exact h'
        exact mem_dst_take.2 ⟨(P' ++ K ++ M ++ Ca).length + m, op', by
          rw [hi]; simp only [List.length_append]; omega, getElem?_appR hm, hd'⟩
  constructor
  · intro r hr
    have hr' : r ∈ par ++ (P ++ M ++ Cb ++ Qb).filterMap aliasDst := hr
    by_cases hn : N r
    · exact Or.inr hn
    · left
      show r ∈ par ++ (P' ++ K ++ M ++ Ca ++ Qa).filterMap aliasDst
      rcases List.mem_append.1 hr' with h | h
      · exact List.mem_append_left _ h
      · refine List.mem_append_right _ ?_
        have := tr r hn (P ++ M ++ Cb ++ Qb).length (P' ++ K ++ M ++ Ca ++ Qa).length (by rw [hL']; omega)
          (fun m1 _ hm => by rw [hL']; omega) (Or.inr rfl) (by rw [List.take_length]; exact h)
        rwa [List.take_length] at this
  · intro i r hr
    by_cases hn : N r
    · exact Or.inl hn
    · right
      rw [readAt_iff] at hr
      rcases hr with ⟨op, hop, hro⟩ | ⟨hi, hrf⟩
      · have hop' : (P' ++ K ++ M ++ Ca ++ Qa)[i]? = some op := hop
        rcases getElem?_app hop' with h1 | ⟨q, hq, hQq⟩
        · rcases getElem?_app h1 with h2 | ⟨c, hc, hCc⟩
          · rcases getElem?_app h2 with h3 | ⟨m, hm, hMm⟩
            · rcases getElem?_app h3 with h4 | ⟨k, hk, hKk⟩
              · rw [hP' op (List.mem_of_getElem? h4)] at hro; cases hro
              · rcases hK k op r hKk hro with h | h
                · exact absurd h hn
                · left
                  obtain ⟨j, op', hj, hop'', hd'⟩ := mem_dst_take.1 h
                  exact mem_dst_take.2 ⟨P'.length + j, op', by omega,
                    getElem?_appL (getElem?_appL (getElem?_appL (getElem?_appR hop''))), hd'⟩
            · right
              have hlt := getElem?_lt hMm
              refine ⟨P.length + m, readAt_iff.2 (Or.inl ⟨op,
                getElem?_appL (getElem?_appL (getElem?_appR hMm)), hro⟩), ?_⟩
              exact tr r hn _ _ (by rw [hm]; simp only [List.length_append]; omega)
                (fun m1 h1 _ => by rw [hm]; simp only [List.length_append]; omega) (Or.inl (by omega))
          · rcases hC op (List.mem_of_getElem? hCc) r hro with h | h | ⟨op0, hop0, hr0⟩
            · exact absurd h hn
            · left
              obtain ⟨m, op', hm, hd'⟩ := mem_dst.1 h
              have := getElem?_lt hm
              exact mem_dst_take.2 ⟨P'.length + m, op', by rw [hc]; simp only [List.length_append]; omega,
                getElem?_appL (getElem?_appL (getElem?_appL (getElem?_appR hm))), hd'⟩
            · right
              obtain ⟨c0, hc0⟩ := List.mem_iff_getElem?.1 hop0
              have hlt := getElem?_lt hc0
              refine ⟨(P ++ M).length + c0, readAt_iff.2 (Or.inl ⟨op0,
                getElem?_appL (getElem?_appR hc0), hr0⟩), ?_⟩
              exact tr r hn _ _ (by rw [hc]; simp only [List.length_append]; omega)
                (fun m1 _ h2 => by rw [hc]; simp only [List.length_append]; omega)
                (Or.inl (by simp only [List.length_append]; omega))
        · rw [hQa op (List.mem_of_getElem? hQq)] at hro; cases hro
      · right
        have hi' : i = (P' ++ K ++ M ++ Ca ++ Qa).length := hi
        refine ⟨(P ++ M ++ Cb ++ Qb).length, readAt_iff.2 (Or.inr ⟨rfl, hrf⟩), ?_⟩
        exact tr r hn _ _ (by rw [hi', hL']; omega) (fun m1 _ h2 => by rw [hi', hL']; omega) (Or.inr hi')

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.FrontV.none
#print axioms Formalization.SkaModel.Total.FrontV.mono
#print axioms Formalization.SkaModel.Total.Live.growN
#print axioms Formalization.SkaModel.Total.blk_gate
