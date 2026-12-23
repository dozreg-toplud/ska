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

/-- A register that the front `K` defines and that is no source is read nowhere in the block before a
definition. -/
theorem front_defined {N : Nat → Prop} {par : List Nat} {P' K rest : List Pole} {fin : Termin} {r : Nat}
    (hP' : ∀ op ∈ P', aliasReads op = []) (hK : RdOps N K) (hr : r ∈ K.filterMap aliasDst) (hn : ¬ N r)
    {i : Nat} (h : ReadAt ⟨par, P' ++ K ++ rest, fin⟩ i r) :
    r ∈ ((P' ++ K ++ rest).take i).filterMap aliasDst := by
  obtain ⟨kk, opd, hkk, hdd⟩ := mem_dst.1 hr
  have hlt := getElem?_lt hkk
  rw [readAt_iff] at h
  rcases h with ⟨op, hop, hro⟩ | ⟨hi, _⟩
  · have hop' : (P' ++ K ++ rest)[i]? = some op := hop
    rcases getElem?_app hop' with h1 | ⟨m, hm, _⟩
    · rcases getElem?_app h1 with h2 | ⟨k, hk, hKk⟩
      · rw [hP' op (List.mem_of_getElem? h2)] at hro; cases hro
      · rcases hK k op r hKk hro with h | h
        · exact absurd h hn
        · obtain ⟨j, op', hj, hop'', hd'⟩ := mem_dst_take.1 h
          exact mem_dst_take.2 ⟨P'.length + j, op', by omega, getElem?_appL (getElem?_appR hop''), hd'⟩
    · exact mem_dst_take.2 ⟨P'.length + kk, opd, by rw [hm]; simp only [List.length_append]; omega,
        getElem?_appL (getElem?_appR hkk), hdd⟩
  · have hi' : i = (P' ++ K ++ rest).length := hi
    exact mem_dst_take.2 ⟨P'.length + kk, opd, by rw [hi']; simp only [List.length_append]; omega,
      getElem?_appL (getElem?_appR hkk), hdd⟩

/-! ## 5. The request ops of the view, in two parts -/

/-- The guards of the requests of the calls whose head block is `k`. -/
def vwCels (soft : TM SoftCall) (k : Nat) : List Pole :=
  ((TreapMap.tap soft).filter fun p => p.2.head == k).flatMap fun p => p.2.req.map fun q => Pole.cel q.1

/-- The fills of the needs of the requests of the calls whose head block is `k`. -/
def vwFills (soft : TM SoftCall) (k : Nat) : List Pole :=
  ((TreapMap.tap soft).filter fun p => p.2.head == k).flatMap fun p =>
    p.2.req.flatMap fun q => fillOps (flattenNeed q.2.1)

theorem reqOps_eq (soft : TM SoftCall) (k : Nat) : reqOps soft k = vwCels soft k ++ vwFills soft k := rfl

theorem mem_vwCels {soft : TM SoftCall} {k : Nat} {op : Pole} :
    op ∈ vwCels soft k ↔ ∃ c e y, HoonMap.get soft c = some e ∧ e.head = k ∧ y ∈ e.req ∧ op = Pole.cel y.1 := by
  unfold vwCels
  constructor
  · intro h
    obtain ⟨p, hp, hop⟩ := List.mem_flatMap.1 h
    obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hop
    exact ⟨p.1, p.2, y, (Formalization.Compiler.TreapMap.mem_tap _ p.1 p.2).mp hp1, by simpa using hp2, hy, rfl⟩
  · rintro ⟨c, e, y, hc, hk, hy, rfl⟩
    exact List.mem_flatMap.2 ⟨(c, e), List.mem_filter.2
      ⟨(Formalization.Compiler.TreapMap.mem_tap _ c e).mpr hc, by simpa using hk⟩, List.mem_map.2 ⟨y, hy, rfl⟩⟩

theorem mem_vwFills {soft : TM SoftCall} {k : Nat} {op : Pole} :
    op ∈ vwFills soft k ↔ ∃ c e y x, HoonMap.get soft c = some e ∧ e.head = k ∧ y ∈ e.req ∧
      x ∈ flattenNeed y.2.1 ∧ op = Pole.imm (A 0) x := by
  unfold vwFills
  constructor
  · intro h
    obtain ⟨p, hp, hop⟩ := List.mem_flatMap.1 h
    obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
    obtain ⟨y, hy, hop2⟩ := List.mem_flatMap.1 hop
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hop2
    exact ⟨p.1, p.2, y, x, (Formalization.Compiler.TreapMap.mem_tap _ p.1 p.2).mp hp1, by simpa using hp2,
      hy, hx, rfl⟩
  · rintro ⟨c, e, y, x, hc, hk, hy, hx, rfl⟩
    exact List.mem_flatMap.2 ⟨(c, e), List.mem_filter.2
      ⟨(Formalization.Compiler.TreapMap.mem_tap _ c e).mpr hc, by simpa using hk⟩,
      List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨x, hx, rfl⟩⟩⟩

theorem aliasDst_renV (u : Nat → Nat) (p : Pole) : aliasDst (renPole u p) = (aliasDst p).map u := by
  cases p <;> rfl

theorem reads_celV {u : Nat → Nat} {x r : Nat} : r ∈ aliasReads (renPole u (Pole.cel x)) ↔ r = u x := by
  simp [renPole, aliasReads, aliasDst, Opt.poleRegs]

theorem reads_immV (u : Nat → Nat) (n : Noun) (x : Nat) : aliasReads (renPole u (Pole.imm n x)) = [] := by
  simp [renPole, aliasReads, aliasDst, Opt.poleRegs]

/-- A destination that the renaming keeps is a destination of the renamed ops. -/
theorem dst_map {u : Nat → Nat} {K : List Pole} {d : Nat} (h : d ∈ K.filterMap aliasDst) (hu : u d = d) :
    d ∈ (K.map (renPole u)).filterMap aliasDst := by
  obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
  exact List.mem_filterMap.2 ⟨renPole u op, List.mem_map_of_mem hop, by rw [aliasDst_renV, hd]; simp [hu]⟩

/-! ## 6. (LIVE-REL) of a gate -/

set_option maxHeartbeats 1600000 in
/-- **(LIVE-REL) of a gate**, from (READ) and (COVER): the step from `s` to `s'` meets the entries `ents` and
the registers `gs` at the block `o` out of the registers `sr` (`FrontV`), the entries `F` in flight keep their
homes, the old registers keep their proxies, and the destinations of the fronts and the registers of the new
records are no proxies behind.  What is live behind at `o` is of `sr`, or was live before and is not of `gs`. -/
theorem LiveRel.ofFront {s s' : GenSf TM} {ents F : List (LazyEnt LS)} {o : Nat} {gs sr : List Nat}
    (hF : FrontV (· ∈ sr)
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s')
    (hsn : ∀ c, HoonMap.get s.soft c = none → HoonMap.get s'.soft c = none)
    (hu : ∀ k b, HoonMap.get s.g.blocks k = some b →
      (∀ x ∈ b.par, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      (∀ p ∈ b.body ++ reqOps s.soft k, ∀ x ∈ Opt.poleRegs p, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      ∀ x ∈ Opt.finRegs b.fin, unproxy s'.g.cond x = unproxy s.g.cond x)
    (hnpK : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, unproxy s'.g.cond d = d)
    (hnpR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, unproxy s'.g.cond ρ = ρ)
    (hhome : ∀ e ∈ F, softHome s' e.o = softHome s e.o) :
    LiveRel (viewE (ents ++ F) s) (viewE F s') [o] gs [o] sr := by
  classical
  -- the two blocks at a label
  have blkD : ∀ k, k ≠ 0 → ∀ b, HoonMap.get s.g.blocks k = some b →
      ∃ (K P P' M Cb Ca Qb Qa : List Pole) (par : List Nat) (fin : Termin),
        viewE (ents ++ F) s k = some ⟨par, P ++ M ++ Cb ++ Qb, fin⟩ ∧
        viewE F s' k = some ⟨par, P' ++ K ++ M ++ Ca ++ Qa, fin⟩ ∧
        (∀ op ∈ P', aliasReads op = []) ∧ (∀ op ∈ Qa, aliasReads op = []) ∧
        (∀ op ∈ Cb, aliasDst op = none) ∧ RdOps (· ∈ sr) K ∧
        (∀ r ∈ P.filterMap aliasDst, r ∈ sr ∨ r ∈ P'.filterMap aliasDst ∨ r ∈ K.filterMap aliasDst) ∧
        (∀ op ∈ Ca, ∀ r ∈ aliasReads op, r ∈ sr ∨ r ∈ K.filterMap aliasDst ∨ ∃ op0 ∈ Cb, r ∈ aliasReads op0) ∧
        (∀ r ∈ Qb.filterMap aliasDst, r ∈ sr ∨ r ∈ P'.filterMap aliasDst ∨ r ∈ K.filterMap aliasDst ∨
          r ∈ Qa.filterMap aliasDst) ∧
        (k = o → ∀ r ∈ gs, r ∈ sr ∨ r ∈ K.filterMap aliasDst) := by
    intro k hk b hb
    obtain ⟨K, hb', hrd, hcv⟩ := hF.blk k b hb
    obtain ⟨h1, h2, h3⟩ := hu k b hb
    have e1 : b.par.map (unproxy s'.g.cond) = b.par.map (unproxy s.g.cond) := List.map_congr_left h1
    have e2 : b.body.map (renPole (unproxy s'.g.cond)) = b.body.map (renPole (unproxy s.g.cond)) :=
      List.map_congr_left (fun p hp => renPole_congr _ _ p (h2 p (List.mem_append_left _ hp)))
    have e3 : renFin (unproxy s'.g.cond) b.fin = renFin (unproxy s.g.cond) b.fin := renFin_congr _ _ _ h3
    have hKd : ∀ d ∈ K.filterMap aliasDst, d ∈ (K.map (renPole (unproxy s'.g.cond))).filterMap aliasDst :=
      fun d hd => dst_map hd (hnpK k b K hb hb' d hd)
    refine ⟨K.map (renPole (unproxy s'.g.cond)), fillOps (entOwnL (ents ++ F) s k), fillOps (entOwnL F s' k),
      b.body.map (renPole (unproxy s.g.cond)), (vwCels s.soft k).map (renPole (unproxy s.g.cond)),
      (vwCels s'.soft k).map (renPole (unproxy s'.g.cond)),
      (vwFills s.soft k).map (renPole (unproxy s.g.cond)) ++ fillOps (entSoftL (ents ++ F) s k),
      (vwFills s'.soft k).map (renPole (unproxy s'.g.cond)) ++ fillOps (entSoftL F s' k),
      b.par.map (unproxy s.g.cond), renFin (unproxy s.g.cond) b.fin, ?_, ?_, fun op h => fillOps_reads h, ?_, ?_,
      hrd, ?_, ?_, ?_, ?_⟩
    · rw [viewE_ne _ _ hk, hb, reqOps_eq]
      simp only [Option.map_some, List.map_append, List.append_assoc]
    · rw [viewE_ne _ _ hk, hb', reqOps_eq]
      simp only [Option.map_some, List.map_append, List.append_assoc, e1, e2, e3]
    · -- the end behind reads nothing
      intro op hop
      rcases List.mem_append.1 hop with h | h
      · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 h
        obtain ⟨c, e, y, x, _, _, _, _, rfl⟩ := mem_vwFills.1 hp0
        exact reads_immV _ _ _
      · exact fillOps_reads h
    · -- the guards before define nothing
      intro op hop
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hop
      obtain ⟨c, e, y, _, _, _, rfl⟩ := mem_vwCels.1 hp0
      rfl
    · -- the fills in front
      intro r hr
      rw [fillOps_dst] at hr
      obtain ⟨e, he, hh, hko, hx⟩ := mem_entOwnL.1 hr
      rcases List.mem_append.1 he with he | he
      · rcases hcv r (Or.inr ⟨e, he, hko, hx⟩) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (hKd r h))
      · refine Or.inr (Or.inl ?_)
        rw [fillOps_dst]
        exact mem_entOwnL.2 ⟨e, he, by rw [hhome e he]; exact hh, hko, hx⟩
    · -- the guards behind
      intro op hop r hr
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hop
      obtain ⟨c, e', y, hc', hk', hy, rfl⟩ := mem_vwCels.1 hp0
      have hr' : r = unproxy s'.g.cond y.1 := reads_celV.1 hr
      cases hs : HoonMap.get s.soft c with
      | none => rw [hsn c hs] at hc'; cases hc'
      | some e =>
        obtain ⟨R, hR, hsrc, _⟩ := hF.req c e hs
        rw [hR] at hc'
        cases hc'
        have hk'' : e.head = k := hk'
        have hy' : y ∈ R ++ e.req := hy
        rcases List.mem_append.1 hy' with hy1 | hy1
        · rcases hsrc y hy1 with h | ⟨b2, K2, hb2, hb2', hd⟩
          · exact Or.inl (by rw [hr']; exact h)
          · rw [hk''] at hb2 hb2'
            have ebb : b2 = b := by rw [hb] at hb2; exact (Option.some.inj hb2).symm
            rw [ebb] at hb2'
            rw [hb'] at hb2'
            have h4 : K ++ b.body = K2 ++ b.body := congrArg Blob.body (Option.some.inj hb2')
            have eK : K = K2 := List.append_cancel_right h4
            rw [← eK] at hd
            have hfix := hnpK k b K hb hb' y.1 hd
            exact Or.inr (Or.inl (by rw [hr', hfix]; exact hKd y.1 hd))
        · refine Or.inr (Or.inr ⟨renPole (unproxy s.g.cond) (Pole.cel y.1),
            List.mem_map_of_mem (mem_vwCels.2 ⟨c, e, y, hs, hk'', hy1, rfl⟩), reads_celV.2 ?_⟩)
          rw [hr']
          exact h2 (Pole.cel y.1) (List.mem_append_right _ (by
            rw [reqOps_eq]; exact List.mem_append_left _ (mem_vwCels.2 ⟨c, e, y, hs, hk'', hy1, rfl⟩)))
            y.1 (by simp [Opt.poleRegs])
    · -- the end before
      intro r hr
      rw [List.filterMap_append] at hr
      rcases List.mem_append.1 hr with h | h
      · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hop
        obtain ⟨c, e, y, x, hs, hk', hy, hx, rfl⟩ := mem_vwFills.1 hp0
        have hrx : r = unproxy s.g.cond x := by
          have : some (unproxy s.g.cond x) = some r := hd
          exact (Option.some.inj this).symm
        obtain ⟨R, hR, _, _⟩ := hF.req c e hs
        have hux : unproxy s'.g.cond x = unproxy s.g.cond x :=
          h2 (Pole.imm (A 0) x) (List.mem_append_right _ (by
            rw [reqOps_eq]; exact List.mem_append_right _ (mem_vwFills.2 ⟨c, e, y, x, hs, hk', hy, hx, rfl⟩)))
            x (by simp [Opt.poleRegs])
        refine Or.inr (Or.inr (Or.inr ?_))
        rw [List.filterMap_append]
        refine List.mem_append_left _ (List.mem_filterMap.2 ⟨renPole (unproxy s'.g.cond) (Pole.imm (A 0) x),
          List.mem_map_of_mem (mem_vwFills.2 ⟨c, _, y, x, hR, hk', List.mem_append_right _ hy, hx, rfl⟩), ?_⟩)
        show some (unproxy s'.g.cond x) = some r
        rw [hux, hrx]
      · rw [fillOps_dst] at h
        obtain ⟨e, he, hh, hx⟩ := mem_entSoftL.1 h
        rcases List.mem_append.1 he with he | he
        · -- an entry of the goal at a soft label of a call whose head is `k`
          cases hp : HoonMap.get s.sofp e.o with
          | none => simp [softHome, hp] at hh
          | some p =>
            cases hc : HoonMap.get s.soft p.o with
            | none => simp [softHome, hp, hc] at hh
            | some c0 =>
              have hk0 : c0.head = k := by simpa [softHome, hp, hc] using hh
              obtain ⟨R, hR, _, hcov⟩ := hF.req p.o c0 hc
              rcases hcov r ⟨e, he, p, hp, rfl, hx⟩ with h | ⟨y, hy, hρ⟩
              · exact Or.inl h
              · refine Or.inr (Or.inr (Or.inr ?_))
                rw [List.filterMap_append]
                refine List.mem_append_left _ (List.mem_filterMap.2
                  ⟨renPole (unproxy s'.g.cond) (Pole.imm (A 0) r),
                    List.mem_map_of_mem (mem_vwFills.2
                      ⟨p.o, _, y, r, hR, hk0, List.mem_append_left _ hy, hρ, rfl⟩), ?_⟩)
                show some (unproxy s'.g.cond r) = some r
                rw [hnpR p.o c0 R hc hR y hy r hρ]
        · refine Or.inr (Or.inr (Or.inr ?_))
          rw [List.filterMap_append, fillOps_dst]
          exact List.mem_append_right _ (mem_entSoftL.2 ⟨e, he, by rw [hhome e he]; exact hh, hx⟩)
    · -- (COVER) of the registers `gs` at `o`
      intro hko r hr
      rcases hcv r (Or.inl ⟨hko, hr⟩) with h | h
      · exact Or.inl h
      · exact Or.inr (hKd r h)
  -- the hypotheses of `Live.growN`
  have key : ∀ k b', viewE F s' k = some b' → ∃ b, viewE (ents ++ F) s k = some b ∧
      (∀ j ∈ getJmps b'.fin, ∃ j0 ∈ getJmps b.fin, j0.there = j.there) ∧
      (∀ r ∈ blockDefs b, r ∈ blockDefs b' ∨ r ∈ sr ∨ ¬ Live (viewE F s') k r) ∧
      ∀ i r, ReadAt b' i r → r ∈ sr ∨ r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst ∨
        ∃ i0, ReadAt b i0 r ∧ (r ∈ b.par → r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst) ∧
          (r ∈ (b.body.take i0).filterMap aliasDst → r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst) := by
    intro k b' hb'
    by_cases hk : k = 0
    · rw [hk, viewE_zero] at hb'; cases hb'
    · cases hraw : HoonMap.get s.g.blocks k with
      | none => rw [viewE_ne _ _ hk, hF.new k hraw] at hb'; cases hb'
      | some b =>
        obtain ⟨K, P, P', M, Cb, Ca, Qb, Qa, par, fin, v1, v2, a1, a2, a3, a4, a5, a6, a7, _⟩ :=
          blkD k hk b hraw
        rw [v2] at hb'
        cases hb'
        obtain ⟨hd, hrd⟩ := blk_gate (· ∈ sr) (par := par) (M := M) (fin := fin) a1 a2 a3 a4 a5 a6 a7
        refine ⟨_, v1, fun j hj => ⟨j, hj, rfl⟩, fun r hr => (hd r hr).elim Or.inl (fun h => Or.inr (Or.inl h)),
          fun i r hr => ?_⟩
        rcases hrd i r hr with h | h | ⟨i0, h1, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨i0, h1, fun hp => Or.inl hp, fun hx => Or.inr (h2 hx)⟩))
  intro h' hh' r hr
  have eo : h' = o := by simpa using hh'
  subst eo
  by_cases hg : r ∈ gs
  · by_cases hs : r ∈ sr
    · exact Or.inl hs
    · exfalso
      obtain ⟨b', hb'⟩ : ∃ b', viewE F s' h' = some b' := by
        cases hr with
        | read hb _ _ _ => exact ⟨_, hb⟩
        | edge hb _ _ _ => exact ⟨_, hb⟩
      have hk : h' ≠ 0 := fun h0 => by rw [h0, viewE_zero] at hb'; cases hb'
      cases hraw : HoonMap.get s.g.blocks h' with
      | none => rw [viewE_ne _ _ hk, hF.new h' hraw] at hb'; cases hb'
      | some b =>
        obtain ⟨K, P, P', M, Cb, Ca, Qb, Qa, par, fin, v1, v2, a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
          blkD h' hk b hraw
        have hK : r ∈ K.filterMap aliasDst := (a8 rfl r hg).resolve_left hs
        have e : P' ++ K ++ M ++ Ca ++ Qa = P' ++ K ++ (M ++ Ca ++ Qa) := by simp only [List.append_assoc]
        rw [e] at v2
        rcases Live.inv hr v2 with ⟨i, hrd, hp, hd⟩ | ⟨j, hj, hl, hd⟩
        · exact hd (front_defined a1 a4 hK hs hrd)
        · apply hd
          show r ∈ par ++ (P' ++ K ++ (M ++ Ca ++ Qa)).filterMap aliasDst
          refine List.mem_append_right _ ?_
          simp only [List.filterMap_append, List.mem_append]
          exact Or.inl (Or.inr hK)
  · rcases Live.growN (· ∈ sr) key hr with hl | hn
    · exact Or.inr ⟨hg, h', List.mem_singleton.2 rfl, hl⟩
    · exact Or.inl hn

/-! ## 7. (DEFS-AT) -/

/-- **(DEFS-AT) of a gate**: a destination of the front of the block `x` is a new register or a register of a
request AT `x` (`C x`); a register of the need of a new record at the call `c` is new or a register of a request
at a soft label of `c` (`D c`).  (The walks' `dfs` / `rnew` say "of some request", which is not enough for
(ARG-ND): a register newly defined at a block must have been defined at the same block before.)  Owed by the
gates beside `FrontV`. -/
structure FrontAt (C D : Nat → Nat → Prop) (s s' : GenSf TM) : Prop where
  blk : ∀ x b K, HoonMap.get s.g.blocks x = some b →
    HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
    ∀ d ∈ K.filterMap aliasDst, s.g.re ≤ d ∨ C x d
  req : ∀ c e R, HoonMap.get s.soft c = some e →
    HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
    ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, s.g.re ≤ ρ ∨ D c ρ

/-! ## 8. (ARG-ND), (ARG-NS) of a gate -/

/-- The definitions of a block of the view: the parameters, the fills in front, the destinations of the middle,
the fills at the end. -/
theorem mem_defs_view {par A B : List Nat} {L : List Pole} {fin : Termin} {r : Nat} :
    r ∈ blockDefs ⟨par, fillOps A ++ L ++ fillOps B, fin⟩ ↔
      r ∈ par ∨ r ∈ A ∨ r ∈ L.filterMap aliasDst ∨ r ∈ B := by
  show r ∈ par ++ (fillOps A ++ L ++ fillOps B).filterMap aliasDst ↔ _
  simp only [List.filterMap_append, List.mem_append, fillOps_dst, or_assoc]

set_option maxHeartbeats 1600000 in
/-- **(ARG-ND) and (ARG-NS) of a gate**, from (DEFS-AT): the gate makes no block and no jump; what a block
defines behind it defined before, or is a new register, or (at `o`) a register of `gs`.  No jump of the view
before passes a register at or above `re-gen` (`hargs`); a register handed back (`sr`) is new or of `gs`. -/
theorem argOfFront {s s' : GenSf TM} {ents F : List (LazyEnt LS)} {o : Nat} {gs sr X : List Nat}
    (hF : FrontV (· ∈ sr)
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s')
    (hA : FrontAt
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s')
    (hsn : ∀ c, HoonMap.get s.soft c = none → HoonMap.get s'.soft c = none)
    (hu : ∀ k b, HoonMap.get s.g.blocks k = some b →
      (∀ x ∈ b.par, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      (∀ p ∈ b.body ++ reqOps s.soft k, ∀ x ∈ Opt.poleRegs p, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      ∀ x ∈ Opt.finRegs b.fin, unproxy s'.g.cond x = unproxy s.g.cond x)
    (hnpK : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, unproxy s'.g.cond d = d)
    (hnpR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, unproxy s'.g.cond ρ = ρ)
    (hhome : ∀ e ∈ F, softHome s' e.o = softHome s e.o)
    (hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none)
    (hargs : ∀ y b j r, viewE (ents ++ F) s y = some b → j ∈ getJmps b.fin → some r ∈ j.args → r < s.g.re)
    (hsr : ∀ r ∈ sr, s.g.re ≤ r ∨ r ∈ gs)
    (hND : ArgND (viewE (ents ++ F) s)) (hNS : ArgNS (viewE (ents ++ F) s) o (gs ++ X)) :
    ArgND (viewE F s') ∧ ArgNS (viewE F s') o (sr ++ X) := by
  classical
  have key : ∀ k b', viewE F s' k = some b' → ∃ b, viewE (ents ++ F) s k = some b ∧
      (∀ j, j ∈ getJmps b'.fin → j ∈ getJmps b.fin) ∧
      ∀ r ∈ blockDefs b', r ∈ blockDefs b ∨ (s.g.re ≤ r ∨ (k = o ∧ r ∈ gs)) := by
    intro k b' hb'
    by_cases hk : k = 0
    · rw [hk, viewE_zero] at hb'; cases hb'
    · cases hraw : HoonMap.get s.g.blocks k with
      | none => rw [viewE_ne _ _ hk, hF.new k hraw] at hb'; cases hb'
      | some b =>
        obtain ⟨K, hbK, _, _⟩ := hF.blk k b hraw
        obtain ⟨h1, h2, h3⟩ := hu k b hraw
        have e1 : b.par.map (unproxy s'.g.cond) = b.par.map (unproxy s.g.cond) := List.map_congr_left h1
        have e3 : renFin (unproxy s'.g.cond) b.fin = renFin (unproxy s.g.cond) b.fin := renFin_congr _ _ _ h3
        have vb : viewE (ents ++ F) s k = some ⟨b.par.map (unproxy s.g.cond),
            fillOps (entOwnL (ents ++ F) s k) ++
              (b.body ++ (vwCels s.soft k ++ vwFills s.soft k)).map (renPole (unproxy s.g.cond)) ++
              fillOps (entSoftL (ents ++ F) s k), renFin (unproxy s.g.cond) b.fin⟩ := by
          rw [viewE_ne _ _ hk, hraw, reqOps_eq]; rfl
        rw [viewE_ne _ _ hk, hbK, reqOps_eq] at hb'
        have hb'' : (⟨b.par.map (unproxy s'.g.cond),
            fillOps (entOwnL F s' k) ++
              (K ++ b.body ++ (vwCels s'.soft k ++ vwFills s'.soft k)).map (renPole (unproxy s'.g.cond)) ++
              fillOps (entSoftL F s' k), renFin (unproxy s'.g.cond) b.fin⟩ : Blob) = b' := Option.some.inj hb'
        subst hb''
        refine ⟨_, vb, fun j hj => by
          show j ∈ getJmps (renFin (unproxy s.g.cond) b.fin)
          rw [← e3]; exact hj, fun r hr => ?_⟩
        rcases mem_defs_view.1 hr with hp | ho | hL | hsf
        · exact Or.inl (mem_defs_view.2 (Or.inl (by rw [← e1]; exact hp)))
        · obtain ⟨e, he, hh, hko, hx⟩ := mem_entOwnL.1 ho
          exact Or.inl (mem_defs_view.2 (Or.inr (Or.inl (mem_entOwnL.2
            ⟨e, List.mem_append_right _ he, by rw [← hhome e he]; exact hh, hko, hx⟩))))
        · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 hL
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hop
          rcases List.mem_append.1 hp0 with hKB | hCF
          · rcases List.mem_append.1 hKB with hK | hB
            · -- a destination of the front
              rw [aliasDst_renV] at hd
              cases hd0 : aliasDst p0 with
              | none => rw [hd0] at hd; cases hd
              | some d =>
                rw [hd0] at hd
                have hdK : d ∈ K.filterMap aliasDst := List.mem_filterMap.2 ⟨p0, hK, hd0⟩
                have hfix := hnpK k b K hraw hbK d hdK
                have erd : r = d := by
                  have : some (unproxy s'.g.cond d) = some r := hd
                  rw [hfix] at this
                  exact (Option.some.inj this).symm
                rw [erd]
                rcases hA.blk k b K hraw hbK d hdK with h | ⟨hko, hg⟩ | ⟨e, he, hko, hx⟩
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨hko, hg⟩)
                · exact Or.inl (mem_defs_view.2 (Or.inr (Or.inl (mem_entOwnL.2
                    ⟨e, List.mem_append_left _ he, by simp [softHome, hko, hnl k b hraw], hko, hx⟩))))
            · -- a destination of the old body
              have ep : renPole (unproxy s'.g.cond) p0 = renPole (unproxy s.g.cond) p0 :=
                renPole_congr _ _ p0 (h2 p0 (List.mem_append_left _ hB))
              rw [ep] at hd
              exact Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inl (List.mem_filterMap.2
                ⟨renPole (unproxy s.g.cond) p0, List.mem_map_of_mem (List.mem_append_left _ hB), hd⟩)))))
          · rcases List.mem_append.1 hCF with hC | hFi
            · obtain ⟨c, e, y, _, _, _, rfl⟩ := mem_vwCels.1 hC
              have : (none : Option Nat) = some r := hd
              cases this
            · obtain ⟨c, e', y, x, hc', hk', hy, hx, rfl⟩ := mem_vwFills.1 hFi
              have hrx : r = unproxy s'.g.cond x := by
                have : some (unproxy s'.g.cond x) = some r := hd
                exact (Option.some.inj this).symm
              cases hs : HoonMap.get s.soft c with
              | none => rw [hsn c hs] at hc'; cases hc'
              | some e =>
                obtain ⟨R, hR, _, _⟩ := hF.req c e hs
                rw [hR] at hc'
                cases hc'
                have hk'' : e.head = k := hk'
                have hy' : y ∈ R ++ e.req := hy
                rcases List.mem_append.1 hy' with hy1 | hy1
                · rw [hnpR c e R hs hR y hy1 x hx] at hrx
                  rw [hrx]
                  rcases hA.req c e R hs hR y hy1 x hx with h | ⟨e0, he0, p, hp, hpo, hx0⟩
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inr (mem_entSoftL.2
                      ⟨e0, List.mem_append_left _ he0, by simp [softHome, hp, hpo, hs, hk''], hx0⟩)))))
                · have hux : unproxy s'.g.cond x = unproxy s.g.cond x :=
                    h2 (Pole.imm (A 0) x) (List.mem_append_right _ (by
                      rw [reqOps_eq]
                      exact List.mem_append_right _ (mem_vwFills.2 ⟨c, e, y, x, hs, hk'', hy1, hx, rfl⟩)))
                      x (by simp [Opt.poleRegs])
                  refine Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inl (List.mem_filterMap.2
                    ⟨renPole (unproxy s.g.cond) (Pole.imm (A 0) x),
                      List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_right _
                        (mem_vwFills.2 ⟨c, e, y, x, hs, hk'', hy1, hx, rfl⟩))), ?_⟩)))))
                  show some (unproxy s.g.cond x) = some r
                  rw [hrx, hux]
        · obtain ⟨e, he, hh, hx⟩ := mem_entSoftL.1 hsf
          exact Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inr (mem_entSoftL.2
            ⟨e, List.mem_append_right _ he, by rw [← hhome e he]; exact hh, hx⟩)))))
  refine ⟨ArgND.of_defs hND (fun k r => s.g.re ≤ r ∨ (k = o ∧ r ∈ gs)) key ?_,
    ArgNS.of_jumps hNS (fun k b' hb' => by
      obtain ⟨b, h1, h2, _⟩ := key k b' hb'
      exact ⟨b, h1, h2⟩) ?_⟩
  · intro y b j r k hb hj hr hg hn
    rcases hn with h | ⟨hko, hgs⟩
    · have := hargs y b j r hb hj hr; omega
    · rw [hko] at hg
      exact hNS y b j hb hj r hr hg (List.mem_append_left _ hgs)
  · intro r hr
    rcases List.mem_append.1 hr with h | h
    · rcases hsr r h with h1 | h1
      · exact Or.inr (fun y b j hb hj hm => by have := hargs y b j r hb hj hm; omega)
      · exact Or.inl (List.mem_append_left _ h1)
    · exact Or.inl (List.mem_append_right _ h)

/-! ## 9. (SRC-ND) of a gate -/

set_option maxHeartbeats 1600000 in
/-- **The definitions of a block behind a gate**: the block before has the same jumps, and what the block
defines behind it defined before, or it is no register handed back (`hnd`, `hndR`: the gate defines none) and is
new or, at `o`, a register of `gs`. -/
theorem defsOfFront {s s' : GenSf TM} {ents F : List (LazyEnt LS)} {o : Nat} {gs sr : List Nat}
    (hF : FrontV (· ∈ sr)
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s')
    (hA : FrontAt
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s')
    (hsn : ∀ c, HoonMap.get s.soft c = none → HoonMap.get s'.soft c = none)
    (hu : ∀ k b, HoonMap.get s.g.blocks k = some b →
      (∀ x ∈ b.par, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      (∀ p ∈ b.body ++ reqOps s.soft k, ∀ x ∈ Opt.poleRegs p, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      ∀ x ∈ Opt.finRegs b.fin, unproxy s'.g.cond x = unproxy s.g.cond x)
    (hnpK : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, unproxy s'.g.cond d = d)
    (hnpR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, unproxy s'.g.cond ρ = ρ)
    (hhome : ∀ e ∈ F, softHome s' e.o = softHome s e.o)
    (hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none)
    (hnd : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, d ∉ sr)
    (hndR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, ρ ∉ sr) :
    ∀ k b', viewE F s' k = some b' → ∃ b, viewE (ents ++ F) s k = some b ∧
      (∀ j, j ∈ getJmps b'.fin → j ∈ getJmps b.fin) ∧
      ∀ r ∈ blockDefs b', r ∈ blockDefs b ∨ (r ∉ sr ∧ (s.g.re ≤ r ∨ (k = o ∧ r ∈ gs))) := by
  classical
    intro k b' hb'
    by_cases hk : k = 0
    · rw [hk, viewE_zero] at hb'; cases hb'
    · cases hraw : HoonMap.get s.g.blocks k with
      | none => rw [viewE_ne _ _ hk, hF.new k hraw] at hb'; cases hb'
      | some b =>
        obtain ⟨K, hbK, _, _⟩ := hF.blk k b hraw
        obtain ⟨h1, h2, h3⟩ := hu k b hraw
        have e1 : b.par.map (unproxy s'.g.cond) = b.par.map (unproxy s.g.cond) := List.map_congr_left h1
        have e3 : renFin (unproxy s'.g.cond) b.fin = renFin (unproxy s.g.cond) b.fin := renFin_congr _ _ _ h3
        have vb : viewE (ents ++ F) s k = some ⟨b.par.map (unproxy s.g.cond),
            fillOps (entOwnL (ents ++ F) s k) ++
              (b.body ++ (vwCels s.soft k ++ vwFills s.soft k)).map (renPole (unproxy s.g.cond)) ++
              fillOps (entSoftL (ents ++ F) s k), renFin (unproxy s.g.cond) b.fin⟩ := by
          rw [viewE_ne _ _ hk, hraw, reqOps_eq]; rfl
        rw [viewE_ne _ _ hk, hbK, reqOps_eq] at hb'
        have hb'' : (⟨b.par.map (unproxy s'.g.cond),
            fillOps (entOwnL F s' k) ++
              (K ++ b.body ++ (vwCels s'.soft k ++ vwFills s'.soft k)).map (renPole (unproxy s'.g.cond)) ++
              fillOps (entSoftL F s' k), renFin (unproxy s'.g.cond) b.fin⟩ : Blob) = b' := Option.some.inj hb'
        subst hb''
        refine ⟨_, vb, fun j hj => by
          show j ∈ getJmps (renFin (unproxy s.g.cond) b.fin)
          rw [← e3]; exact hj, fun r hr => ?_⟩
        rcases mem_defs_view.1 hr with hp | ho | hL | hsf
        · exact Or.inl (mem_defs_view.2 (Or.inl (by rw [← e1]; exact hp)))
        · obtain ⟨e, he, hh, hko, hx⟩ := mem_entOwnL.1 ho
          exact Or.inl (mem_defs_view.2 (Or.inr (Or.inl (mem_entOwnL.2
            ⟨e, List.mem_append_right _ he, by rw [← hhome e he]; exact hh, hko, hx⟩))))
        · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 hL
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hop
          rcases List.mem_append.1 hp0 with hKB | hCF
          · rcases List.mem_append.1 hKB with hK | hB
            · -- a destination of the front
              rw [aliasDst_renV] at hd
              cases hd0 : aliasDst p0 with
              | none => rw [hd0] at hd; cases hd
              | some d =>
                rw [hd0] at hd
                have hdK : d ∈ K.filterMap aliasDst := List.mem_filterMap.2 ⟨p0, hK, hd0⟩
                have hfix := hnpK k b K hraw hbK d hdK
                have erd : r = d := by
                  have : some (unproxy s'.g.cond d) = some r := hd
                  rw [hfix] at this
                  exact (Option.some.inj this).symm
                rw [erd]
                rcases hA.blk k b K hraw hbK d hdK with h | ⟨hko, hg⟩ | ⟨e, he, hko, hx⟩
                · exact Or.inr ⟨hnd k b K hraw hbK d hdK, Or.inl h⟩
                · exact Or.inr ⟨hnd k b K hraw hbK d hdK, Or.inr ⟨hko, hg⟩⟩
                · exact Or.inl (mem_defs_view.2 (Or.inr (Or.inl (mem_entOwnL.2
                    ⟨e, List.mem_append_left _ he, by simp [softHome, hko, hnl k b hraw], hko, hx⟩))))
            · -- a destination of the old body
              have ep : renPole (unproxy s'.g.cond) p0 = renPole (unproxy s.g.cond) p0 :=
                renPole_congr _ _ p0 (h2 p0 (List.mem_append_left _ hB))
              rw [ep] at hd
              exact Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inl (List.mem_filterMap.2
                ⟨renPole (unproxy s.g.cond) p0, List.mem_map_of_mem (List.mem_append_left _ hB), hd⟩)))))
          · rcases List.mem_append.1 hCF with hC | hFi
            · obtain ⟨c, e, y, _, _, _, rfl⟩ := mem_vwCels.1 hC
              have : (none : Option Nat) = some r := hd
              cases this
            · obtain ⟨c, e', y, x, hc', hk', hy, hx, rfl⟩ := mem_vwFills.1 hFi
              have hrx : r = unproxy s'.g.cond x := by
                have : some (unproxy s'.g.cond x) = some r := hd
                exact (Option.some.inj this).symm
              cases hs : HoonMap.get s.soft c with
              | none => rw [hsn c hs] at hc'; cases hc'
              | some e =>
                obtain ⟨R, hR, _, _⟩ := hF.req c e hs
                rw [hR] at hc'
                cases hc'
                have hk'' : e.head = k := hk'
                have hy' : y ∈ R ++ e.req := hy
                rcases List.mem_append.1 hy' with hy1 | hy1
                · rw [hnpR c e R hs hR y hy1 x hx] at hrx
                  rw [hrx]
                  rcases hA.req c e R hs hR y hy1 x hx with h | ⟨e0, he0, p, hp, hpo, hx0⟩
                  · exact Or.inr ⟨hndR c e R hs hR y hy1 x hx, Or.inl h⟩
                  · exact Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inr (mem_entSoftL.2
                      ⟨e0, List.mem_append_left _ he0, by simp [softHome, hp, hpo, hs, hk''], hx0⟩)))))
                · have hux : unproxy s'.g.cond x = unproxy s.g.cond x :=
                    h2 (Pole.imm (A 0) x) (List.mem_append_right _ (by
                      rw [reqOps_eq]
                      exact List.mem_append_right _ (mem_vwFills.2 ⟨c, e, y, x, hs, hk'', hy1, hx, rfl⟩)))
                      x (by simp [Opt.poleRegs])
                  refine Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inl (List.mem_filterMap.2
                    ⟨renPole (unproxy s.g.cond) (Pole.imm (A 0) x),
                      List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_right _
                        (mem_vwFills.2 ⟨c, e, y, x, hs, hk'', hy1, hx, rfl⟩))), ?_⟩)))))
                  show some (unproxy s.g.cond x) = some r
                  rw [hrx, hux]
        · obtain ⟨e, he, hh, hx⟩ := mem_entSoftL.1 hsf
          exact Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inr (mem_entSoftL.2
            ⟨e, List.mem_append_right _ he, by rw [← hhome e he]; exact hh, hx⟩)))))

/-- **(SRC-ND) of a gate.**  A request before keeps its source through the proxies (`hsrcU`), which is an old
register (`hsrcOld`); if it is a register of `gs` that is not handed back, the block of its bond does not reach
`o` (`hsrcG`).  A register handed back is defined by nothing at or below the block of an open bond before
(`hsrD`).  A new record whose source is no register handed back (`+mede` at a soft label: the immediate in front
of the head block) is the site's (`hmede`). -/
theorem srcOfFront {s s' : GenSf TM} {ents F : List (LazyEnt LS)} {o : Nat} {gs sr : List Nat}
    (hF : FrontV (· ∈ sr)
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s')
    (hA : FrontAt
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s')
    (hsn : ∀ c, HoonMap.get s.soft c = none → HoonMap.get s'.soft c = none)
    (hu : ∀ k b, HoonMap.get s.g.blocks k = some b →
      (∀ x ∈ b.par, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      (∀ p ∈ b.body ++ reqOps s.soft k, ∀ x ∈ Opt.poleRegs p, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      ∀ x ∈ Opt.finRegs b.fin, unproxy s'.g.cond x = unproxy s.g.cond x)
    (hnpK : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, unproxy s'.g.cond d = d)
    (hnpR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, unproxy s'.g.cond ρ = ρ)
    (hhome : ∀ e ∈ F, softHome s' e.o = softHome s e.o)
    (hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none)
    (hnd : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, d ∉ sr)
    (hndR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, ρ ∉ sr)
    (hsrcU : ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req →
      unproxy s'.g.cond y.1 = unproxy s.g.cond y.1)
    (hsrcOld : ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req → unproxy s.g.cond y.1 < s.g.re)
    (hsrcG : ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req → unproxy s.g.cond y.1 ∈ gs →
      unproxy s.g.cond y.1 ∉ sr → ¬ GFrom (viewE (ents ++ F) s) c o)
    (hsrD : ∀ r ∈ sr, ∀ c, (HoonMap.get s.soft c).isSome = true → ¬ DefB (viewE (ents ++ F) s) c r)
    (hmede : ∀ c e R y, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } → y ∈ R →
      unproxy s'.g.cond y.1 ∉ sr → ¬ DefB (viewE F s') c (unproxy s'.g.cond y.1))
    (h0 : SrcNDv (viewE (ents ++ F) s) s) : SrcNDv (viewE F s') s' := by
  have key := defsOfFront hF hA hsn hu hnpK hnpR hhome hnl hnd hndR
  intro c c' hc' q hq hd
  cases hs : HoonMap.get s.soft c with
  | none => rw [hsn c hs] at hc'; cases hc'
  | some e =>
    obtain ⟨R, hR, _, _⟩ := hF.req c e hs
    rw [hR] at hc'
    cases hc'
    have hq' : q ∈ R ++ e.req := hq
    obtain ⟨z, bz, hg, hz, hx⟩ := hd
    obtain ⟨b, hb, _, hdf⟩ := key z bz hz
    have hg0 : GFrom (viewE (ents ++ F) s) c z := gFrom_congr (fun k bk hk => by
      obtain ⟨b0, h1, h2, _⟩ := key k bk hk
      exact ⟨b0, h1, fun j hj => ⟨j, h2 j hj, rfl⟩⟩) hg
    rcases List.mem_append.1 hq' with hq1 | hq1
    · by_cases hin : unproxy s'.g.cond q.1 ∈ sr
      · rcases hdf _ hx with h | ⟨hns, _⟩
        · exact hsrD _ hin c (by rw [hs]; rfl) ⟨z, b, hg0, hb, h⟩
        · exact hns hin
      · exact hmede c e R q hs hR hq1 hin ⟨z, bz, hg, hz, hx⟩
    · have eu := hsrcU c e q hs hq1
      rw [eu] at hx
      rcases hdf _ hx with h | ⟨hns, h | ⟨hzo, hgs⟩⟩
      · exact h0 c e hs q hq1 ⟨z, b, hg0, hb, h⟩
      · have := hsrcOld c e q hs hq1; omega
      · rw [hzo] at hg0
        exact hsrcG c e q hs hq1 hgs hns hg0

/-! ## 10. The consumer: the three clauses of a gate -/

/-- **The three clauses of a gate, between the side of the goal and the side handed back** (`VwG`), from
(READ) and (COVER) (`FrontV`) and (DEFS-AT) (`FrontAt`).  The gate goes from `s` to `s'`, makes no block, meets
the entries `ents` and the sure registers `gs` at `o` out of the registers `sr`, and hands back `sr` at `o` with
no entry.  The other binders are facts of the two states (see `LiveRel.ofFront`, `argOfFront`, `srcOfFront`). -/
theorem VwG.ofFront {s s' : GenSf TM} {ents : List (LazyEnt LS)} {o : Nat} {gs sr : List Nat}
    (hF : FrontV (· ∈ sr)
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s')
    (hA : FrontAt
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s')
    (hsn : ∀ c, HoonMap.get s.soft c = none → HoonMap.get s'.soft c = none)
    (hu : ∀ k b, HoonMap.get s.g.blocks k = some b →
      (∀ x ∈ b.par, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      (∀ p ∈ b.body ++ reqOps s.soft k, ∀ x ∈ Opt.poleRegs p, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      ∀ x ∈ Opt.finRegs b.fin, unproxy s'.g.cond x = unproxy s.g.cond x)
    (hnpK : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, unproxy s'.g.cond d = d)
    (hnpR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, unproxy s'.g.cond ρ = ρ)
    (hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none)
    (hnd : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, d ∉ sr)
    (hndR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, ρ ∉ sr)
    (hhome : ∀ F, FlightOK s F → FlightApart s ⟨Sure.bunt, ents⟩ F →
      ∀ e ∈ F, softHome s' e.o = softHome s e.o)
    (hargs : ∀ k b, HoonMap.get s.g.blocks k = some b →
      ∀ j ∈ getJmps (renFin (unproxy s.g.cond) b.fin), ∀ r, some r ∈ j.args → r < s.g.re)
    (hsr : ∀ r ∈ sr, s.g.re ≤ r ∨ r ∈ gs)
    (hsrcU : ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req →
      unproxy s'.g.cond y.1 = unproxy s.g.cond y.1)
    (hsrcOld : ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req → unproxy s.g.cond y.1 < s.g.re)
    (hsrcG : ∀ F, FlightOK s F → ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req →
      unproxy s.g.cond y.1 ∈ gs → unproxy s.g.cond y.1 ∉ sr → ¬ GFrom (viewE (ents ++ F) s) c o)
    (hsrD : ∀ F, FlightOK s F →
      (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re ∧ r ∉ sideRegs ents gs) →
      ∀ r ∈ sr, ∀ c, (HoonMap.get s.soft c).isSome = true → ¬ DefB (viewE (ents ++ F) s) c r)
    (hmede : ∀ F, FlightOK s F → ∀ c e R y, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } → y ∈ R →
      unproxy s'.g.cond y.1 ∉ sr → ¬ DefB (viewE F s') c (unproxy s'.g.cond y.1)) :
    VwG s s' ents o gs [] o sr := by
  have hargsV : ∀ F y b j r, viewE (ents ++ F) s y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
      r < s.g.re := by
    intro F y b j r hb hj hr
    by_cases hy : y = 0
    · rw [hy, viewE_zero] at hb; cases hb
    · rw [viewE_ne _ _ hy] at hb
      cases hraw : HoonMap.get s.g.blocks y with
      | none => rw [hraw] at hb; cases hb
      | some b0 =>
        rw [hraw] at hb
        have eb := Option.some.inj hb
        subst eb
        exact hargs y b0 hraw j hj r hr
  exact ⟨fun F hFo hFa => LiveRel.ofFront hF hsn hu hnpK hnpR (hhome F hFo hFa),
    fun F X hFo hFa hFr hX hND hNS =>
      argOfFront hF hA hsn hu hnpK hnpR (hhome F hFo hFa) hnl (hargsV F) hsr hND hNS,
    fun F hFo hFa hFr h0 =>
      srcOfFront hF hA hsn hu hnpK hnpR (hhome F hFo hFa) hnl hnd hndR hsrcU hsrcOld (hsrcG F hFo)
        (hsrD F hFo hFr) (hmede F hFo) h0⟩

/-- **The consumer in the form of a whole call**: the gate toward the need `laz` at `o` handing back the sure
need `sr0` at `o`. -/
theorem VwN.ofFront {s s' : GenSf TM} {laz : Lazy LS} {o : Nat} {sr0 : Sure LS}
    (h : VwG s s' laz.ents o (flattenNeed laz.sure.ned) [] o (flattenNeed sr0.ned)) :
    VwN s s' laz (jmp0 o) ⟨ofSure sr0, jmp0 o⟩ :=
  VwG.toN h

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.FrontV.none
#print axioms Formalization.SkaModel.Total.FrontV.mono
#print axioms Formalization.SkaModel.Total.Live.growN
#print axioms Formalization.SkaModel.Total.blk_gate
#print axioms Formalization.SkaModel.Total.LiveRel.ofFront
#print axioms Formalization.SkaModel.Total.argOfFront
#print axioms Formalization.SkaModel.Total.srcOfFront
#print axioms Formalization.SkaModel.Total.VwG.ofFront
#print axioms Formalization.SkaModel.Total.VwN.ofFront
