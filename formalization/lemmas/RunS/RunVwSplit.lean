import lemmas.RunS.RunVwCopy
import lemmas.RunS.RunFrontV
import lemmas.RunS.RunInto

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view laws of `+split` and `+into` at the entries that are no soft labels (track VC, run one, 2026-12-23)

`+split` (Hoon 6611) and `+into` (Hoon 6522) make the block `o = [~ ~ %hop then.nex]`, take the sure need
apart at `o` (`+split-sure` 6547, `+into-sure` 6457) and then run ONE `spin-split` over the entries: an entry at
a soft label goes to `+soft-split` / `+soft-into`, any other entry has its sure need taken apart at its own
block.  The view clauses of the gate are assembled entry by entry, so that the entries at soft labels (track V)
and the others (this file) meet in one proof:

1. the ops of one front: `SplitL.opsV`, `IntoL.opsV` = (READ), (COVER), (DEFS-AT) of `+split-need` 6564 and of
   `+into-need` 6478 in terms of the two needs handed back (`OpsV`);
2. `OpsV.frontSure`, `OpsV.frontEnt`: one front as a step `FrontE` (`RunVwGate2.lean`), at the new block for the
   sure need, at the block of an entry that is no soft label for the entry;
3. `Turn`, `Turns`, `Turns.vw`: the turn of one entry in the spin, and the fold of `VwG.then` / `VwG.frame`
   over the turns;
4. the turns of the entries that are no soft labels, the sure step, the step from the spin to `Turns`
   (`spin_turns`, generic in the gate and in the turn of an entry), and `VwG.split`, `VwG.into` for a need with
   no entry at a soft label.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. The ops of one front -/

/-- (READ) from the reads of each op alone. -/
theorem RdOps.of_all {S : Nat → Prop} {K : List Pole} (h : ∀ p ∈ K, ∀ ρ ∈ aliasReads p, S ρ) : RdOps S K :=
  fun i op ρ hi hρ => Or.inl (h op (List.mem_of_getElem? hi) ρ hρ)

/-- (READ) of ops in front of ops, taken apart. -/
theorem RdOps.unappend {S : Nat → Prop} : ∀ {K1 K2 : List Pole}, RdOps S (K1 ++ K2) →
    RdOps S K1 ∧ RdOps (fun ρ => S ρ ∨ ρ ∈ K1.filterMap aliasDst) K2
  | [], K2, h => ⟨RdOps.nil S, h.mono fun ρ hρ => Or.inl hρ⟩
  | op :: K1, K2, h => by
    have h' : RdOps S (op :: (K1 ++ K2)) := h
    obtain ⟨a, b⟩ := h'.uncons
    obtain ⟨c, d⟩ := RdOps.unappend b
    refine ⟨RdOps.cons a c, d.mono fun ρ hρ => ?_⟩
    rcases hρ with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (dsts_cons_iff.2 (Or.inl h1))
    · exact Or.inr (dsts_cons_iff.2 (Or.inr h1))

/-- What `[%con a b d]` reads. -/
theorem reads_conV {a b d ρ : Nat} (h : ρ ∈ aliasReads (Pole.con a b d)) : ρ = a ∨ ρ = b := by
  have h1 : ρ ∈ [a, b, d].erase d := h
  have h2 : ρ ∈ [a, b, d] := List.mem_of_mem_erase h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with h2 | h2 | h2
  · exact Or.inl h2
  · exact Or.inr h2
  · by_cases e1 : a = d
    · exact Or.inl (h2.trans e1.symm)
    · by_cases e2 : b = d
      · exact Or.inr (h2.trans e2.symm)
      · exfalso
        have h3 : [a, b, d].erase d = [a, b] := by simp [e1, e2]
        rw [h3, h2] at h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with h1 | h1
        · exact e1 h1.symm
        · exact e2 h1.symm

/-- What a move out of `R` or an immediate reads. -/
theorem MvIn.reads0 {R : Nat → Prop} {p : Pole} (h : MvIn R p) {ρ : Nat} (hρ : ρ ∈ aliasReads p) : R ρ := by
  rcases h with ⟨a, d, rfl, ha⟩ | ⟨v, d, rfl⟩
  · have h1 : ρ ∈ [a, d].erase d := hρ
    rw [erase_pair_mem h1]
    exact ha
  · have h1 : ρ ∈ [d].erase d := hρ
    simp at h1

/-- The ops of `+must-at` (Hoon 6603) are those of `+lax-whole` on its register: moves out of it, immediates. -/
theorem _root_.Formalization.SkaModel.RunSpec.MustL.mvOps {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh) :
    MvOps (fun a => a = hr) Kh := by
  cases M with
  | both _ _ _ => exact fun p hp => (by cases hp)
  | this _ => exact fun p hp => (by cases hp)
  | pair _ _ _ _ => exact fun p hp => (by cases hp)
  | none _ _ => exact fun p hp => (by cases hp)
  | lax g r h t _ hw => exact laxWholeOps_mv (R := fun a => a = hr) rfl g r h t

/-- The register of `+must-at` is a register of the need it hands back. -/
theorem _root_.Formalization.SkaModel.RunSpec.MustL.topIn {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh) :
    hr ∈ flattenNeed nh := by
  cases M <;> simp [flattenNeed]

/-- `+lax-whole` (Hoon 6219) writes every register of the `%lax` need. -/
theorem laxWhole_dst (w g r : Nat) (h t : Need) {ρ : Nat} (hρ : ρ ∈ flattenNeed (Need.lax g r h t)) :
    ρ ∈ (laxWholeOps w g r h t).filterMap aliasDst := by
  unfold laxWholeOps
  simp only [flattenNeed, List.mem_cons] at hρ
  rcases hρ with rfl | rfl | hρ
  · exact List.mem_filterMap.2 ⟨Pole.imm (A 0) ρ, by simp, rfl⟩
  · exact List.mem_filterMap.2 ⟨Pole.mov w ρ, by simp, rfl⟩
  · exact List.mem_filterMap.2 ⟨Pole.imm (A 0) ρ,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨ρ, hρ, rfl⟩)), rfl⟩

/-- (COVER) of `+must-at`: a register of the need is of the need handed back, or written. -/
theorem _root_.Formalization.SkaModel.RunSpec.MustL.cover {N : Nat} {h nh : Need} {hr : Nat} {Kh : List Pole} (M : MustL N h hr nh Kh) :
    ∀ ρ ∈ flattenNeed h, ρ ∈ flattenNeed nh ∨ ρ ∈ Kh.filterMap aliasDst := by
  intro ρ hρ
  cases M with
  | both _ _ _ => exact Or.inl hρ
  | this _ => exact Or.inl hρ
  | pair p q _ hw =>
    refine Or.inl ?_
    show ρ ∈ hr :: (flattenNeed p ++ flattenNeed q)
    exact List.mem_cons_of_mem _ hρ
  | none _ hw => exact absurd hρ (by simp [flattenNeed])
  | lax g r h t _ hw => exact Or.inr (laxWhole_dst hr g r h t hρ)

/-- (READ) of `+split-need` (Hoon 6564): every op reads registers of the two halves. -/
theorem _root_.Formalization.SkaModel.RunSpec.SplitL.reads {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K) :
    ∀ p ∈ K, ∀ ρ ∈ aliasReads p, ρ ∈ flattenNeed nh ++ flattenNeed nt := by
  intro p hp ρ hρ
  cases S with
  | pair _ _ => cases hp
  | none => cases hp
  | this r h t hh ht hne =>
    rw [List.mem_singleton.1 hp] at hρ
    rcases reads_conV hρ with e | e
    · rw [e]; simp [flattenNeed]
    · rw [e]; simp [flattenNeed]
  | @both r h t nh' nt' hr tl Kh Kt mh mt hne =>
    rcases List.mem_cons.1 hp with e | hp
    · rw [e] at hρ
      rcases reads_conV hρ with e | e
      · rw [e]; exact List.mem_append_left _ mh.topIn
      · rw [e]; exact List.mem_append_right _ mt.topIn
    · rcases List.mem_append.1 hp with hp | hp
      · have e : ρ = tl := (mt.mvOps p hp).reads0 hρ
        rw [e]; exact List.mem_append_right _ mt.topIn
      · have e : ρ = hr := (mh.mvOps p hp).reads0 hρ
        rw [e]; exact List.mem_append_left _ mh.topIn
  | lax g r h t =>
    exact ((laxPartsOps_mv (fun _ => False) g r p hp).reads0 hρ).elim

/-- (COVER) of `+split-need`: a register of the need is of a half, or written. -/
theorem _root_.Formalization.SkaModel.RunSpec.SplitL.cover {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K) :
    ∀ ρ ∈ flattenNeed ned, ρ ∈ flattenNeed nh ++ flattenNeed nt ∨ ρ ∈ K.filterMap aliasDst := by
  intro ρ hρ
  cases S with
  | pair p q => exact Or.inl hρ
  | none => exact absurd hρ (by simp [flattenNeed])
  | this r h t hh ht hne =>
    simp only [flattenNeed, List.mem_cons, List.not_mem_nil, or_false] at hρ
    exact Or.inr (List.mem_filterMap.2 ⟨Pole.con h t r, List.mem_singleton.2 rfl, by rw [hρ]; rfl⟩)
  | @both r h t nh' nt' hr tl Kh Kt mh mt hne =>
    simp only [flattenNeed, List.mem_cons, List.mem_append] at hρ
    rcases hρ with e | hρ | hρ
    · exact Or.inr (dsts_cons_iff.2 (Or.inl (by rw [e]; rfl)))
    · rcases mh.cover ρ hρ with h1 | h1
      · exact Or.inl (List.mem_append_left _ h1)
      · refine Or.inr (dsts_cons_iff.2 (Or.inr ?_))
        rw [List.filterMap_append]
        exact List.mem_append_right _ h1
    · rcases mt.cover ρ hρ with h1 | h1
      · exact Or.inl (List.mem_append_right _ h1)
      · refine Or.inr (dsts_cons_iff.2 (Or.inr ?_))
        rw [List.filterMap_append]
        exact List.mem_append_left _ h1
  | lax g r h t =>
    simp only [flattenNeed, List.mem_cons] at hρ
    rcases hρ with e | e | hρ
    · exact Or.inr (List.mem_filterMap.2 ⟨Pole.imm (A 1) g, by simp [laxPartsOps], by rw [e]; rfl⟩)
    · exact Or.inr (List.mem_filterMap.2 ⟨Pole.imm (A 0) r, by simp [laxPartsOps], by rw [e]; rfl⟩)
    · exact Or.inl hρ

/-- **The ops `K` of one front**, put in front of a block for a need with the registers `ned`, against the
registers `nw` of the needs handed back, at the counter `N` of registers: (READ) a read is of `nw` or of the
destination of an op in front; (COVER) a register of the need is of `nw` or written; every register named is
of the need or new; so is every register of `nw`. -/
structure OpsV (N : Nat) (ned nw : List Nat) (K : List Pole) : Prop where
  rd : RdOps (fun ρ => ρ ∈ nw) K
  cov : ∀ ρ ∈ ned, ρ ∈ nw ∨ ρ ∈ K.filterMap aliasDst
  regs : ∀ p ∈ K, ∀ z ∈ Opt.poleRegs p, z ∈ ned ∨ N ≤ z
  nws : ∀ ρ ∈ nw, ρ ∈ ned ∨ N ≤ ρ

/-- The ops of `+split-need`. -/
theorem _root_.Formalization.SkaModel.RunSpec.SplitL.opsV {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitL N ned nh nt K) :
    OpsV N (flattenNeed ned) (flattenNeed nh ++ flattenNeed nt) K :=
  ⟨RdOps.of_all S.reads, S.cover, S.kregs, S.regs⟩

/-- **(READ) and (COVER) of `+into-need`** (Hoon 6478) along the way to the axis.  The ops stand as `C ++ Mu`:
`C` (`con`, `+lax-parts`) with those of a deeper step in front, `Mu` (`+lax-whole` of `+must-at`) behind.  A
`con` of `C` reads the own register of the half walked into, which a `con` of the deeper `C` writes; `Mu` writes
registers below the own register only: the third clause, which the induction carries. -/
theorem _root_.Formalization.SkaModel.RunSpec.IntoL.view : ∀ {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {C Mu : List Pole},
    IntoL N M axe ned nd sibs C Mu → (flattenNeed ned).Nodup → (∀ z ∈ flattenNeed ned, z < N) →
    RdOps (fun ρ => ρ ∈ flattenNeed nd ++ flattenNeed (rollSibs sibs)) (C ++ Mu) ∧
    (∀ ρ ∈ flattenNeed ned,
      ρ ∈ flattenNeed nd ++ flattenNeed (rollSibs sibs) ∨ ρ ∈ (C ++ Mu).filterMap aliasDst) ∧
    (∀ ρ ∈ flattenNeed ned, ρ ∉ innerRegs ned →
      ρ ∈ flattenNeed nd ++ flattenNeed (rollSibs sibs) ∨ ρ ∈ C.filterMap aliasDst) := by
  intro N M axe ned nd sibs C Mu I
  induction I with
  | stop N axe ned h1 =>
    intro _ _
    have e : flattenNeed ned ++ flattenNeed (rollSibs []) = flattenNeed ned := by
      show flattenNeed ned ++ [] = _
      rw [List.append_nil]
    exact ⟨RdOps.nil _, fun ρ hρ => Or.inl (by rw [e]; exact hρ), fun ρ hρ _ => Or.inl (by rw [e]; exact hρ)⟩
  | step N N1 M axe hb ned nh nt c mm nd sibs C Mu h2 eh S hN hnd' hregs hK hc hm I ih =>
    intro hnd hreg
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
    -- the half walked into and the sibling
    have hcont : (flattenNeed (if hb then nh else nt)).Nodup ∧
        (∀ z ∈ flattenNeed (if hb then nh else nt), z < N1) ∧
        (∀ z ∈ innerRegs (if hb then nh else nt), z ∈ innerRegs ned) ∧
        (∀ ρ ∈ flattenNeed nh ++ flattenNeed nt,
          ρ ∈ flattenNeed (if hb then nh else nt) ∨ ρ ∈ flattenNeed (if hb then nt else nh)) ∧
        (∀ p ∈ c, ∀ z ∈ Opt.poleRegs p, z ∉ innerRegs (if hb then nh else nt)) := by
      cases hb
      · exact ⟨n2, fun z hz => hregs z (List.mem_append_right _ hz), S.inner.2,
          fun ρ hρ => (List.mem_append.1 hρ).symm, fun p hp z hz => (hc p hp z hz).2⟩
      · exact ⟨n1, fun z hz => hregs z (List.mem_append_left _ hz), S.inner.1,
          fun ρ hρ => List.mem_append.1 hρ, fun p hp z hz => (hc p hp z hz).1⟩
    obtain ⟨k1, k2, k3, k4, k5⟩ := hcont
    obtain ⟨ihA, ihB, ihC⟩ := ih k1 k2
    obtain ⟨_, _, _, _, f5⟩ := I.facts k1 k2
    have hperm : (flattenNeed nd ++ flattenNeed (rollSibs ((hb, if hb then nt else nh) :: sibs))).Perm
        ((flattenNeed nd ++ flattenNeed (rollSibs sibs)) ++ flattenNeed (if hb then nt else nh)) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ (side_perm hb (rollSibs sibs) _)
    have hS1 : ∀ ρ, ρ ∈ flattenNeed nd ++ flattenNeed (rollSibs sibs) →
        ρ ∈ flattenNeed nd ++ flattenNeed (rollSibs ((hb, if hb then nt else nh) :: sibs)) :=
      fun ρ h => hperm.mem_iff.2 (List.mem_append_left _ h)
    have hS2 : ∀ ρ, ρ ∈ flattenNeed (if hb then nt else nh) →
        ρ ∈ flattenNeed nd ++ flattenNeed (rollSibs ((hb, if hb then nt else nh) :: sibs)) :=
      fun ρ h => hperm.mem_iff.2 (List.mem_append_right _ h)
    refine ⟨?_, fun ρ hρ => ?_, fun ρ hρ htop => ?_⟩
    · -- (READ)
      obtain ⟨rC, rMu⟩ := ihA.unappend
      have rc : RdOps (fun ρ => ρ ∈ flattenNeed nd ++
          flattenNeed (rollSibs ((hb, if hb then nt else nh) :: sibs)) ∨ ρ ∈ C.filterMap aliasDst) c :=
        RdOps.of_all (fun p hp ρ hρ => by
          rcases k4 ρ (S.reads p (List.mem_append_left _ hp) ρ hρ) with h1 | h1
          · rcases ihC ρ h1 (k5 p hp ρ (aliasReads_sub hρ)) with h3 | h3
            · exact Or.inl (hS1 ρ h3)
            · exact Or.inr h3
          · exact Or.inl (hS2 ρ h1))
      have r1 := RdOps.append (rC.mono hS1) rc
      have r2 : RdOps (fun ρ => ρ ∈ flattenNeed nd ++
          flattenNeed (rollSibs ((hb, if hb then nt else nh) :: sibs)) ∨ ρ ∈ (C ++ c).filterMap aliasDst) Mu :=
        rMu.mono (fun ρ hρ => by
          rcases hρ with h | h
          · exact Or.inl (hS1 ρ h)
          · refine Or.inr ?_
            rw [List.filterMap_append]
            exact List.mem_append_left _ h)
      have r3 : RdOps (fun ρ => ρ ∈ flattenNeed nd ++
          flattenNeed (rollSibs ((hb, if hb then nt else nh) :: sibs)) ∨
            ρ ∈ ((C ++ c) ++ Mu).filterMap aliasDst) mm :=
        RdOps.of_all (fun p hp ρ hρ => by
          rcases k4 ρ (S.reads p (List.mem_append_right _ hp) ρ hρ) with h1 | h1
          · rcases ihB ρ h1 with h3 | h3
            · exact Or.inl (hS1 ρ h3)
            · refine Or.inr ?_
              simp only [List.filterMap_append, List.mem_append] at h3 ⊢
              rcases h3 with h3 | h3
              · exact Or.inl (Or.inl h3)
              · exact Or.inr h3
          · exact Or.inl (hS2 ρ h1))
      have r4 := RdOps.append (RdOps.append r1 r2) r3
      have e : (C ++ c) ++ (Mu ++ mm) = ((C ++ c) ++ Mu) ++ mm := (List.append_assoc _ _ _).symm
      rw [e]
      exact r4
    · -- (COVER)
      rcases S.cover ρ hρ with h1 | h1
      · rcases k4 ρ h1 with h2 | h2
        · rcases ihB ρ h2 with h3 | h3
          · exact Or.inl (hS1 ρ h3)
          · refine Or.inr ?_
            simp only [List.filterMap_append, List.mem_append] at h3 ⊢
            rcases h3 with h3 | h3
            · exact Or.inl (Or.inl h3)
            · exact Or.inr (Or.inl h3)
        · exact Or.inl (hS2 ρ h2)
      · refine Or.inr ?_
        simp only [List.filterMap_append, List.mem_append] at h1 ⊢
        rcases h1 with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h1)
    · -- the own registers: written by `C`
      rcases S.cover ρ hρ with h1 | h1
      · rcases k4 ρ h1 with h2 | h2
        · rcases ihB ρ h2 with h3 | h3
          · exact Or.inl (hS1 ρ h3)
          · rw [List.filterMap_append] at h3
            rcases List.mem_append.1 h3 with h3 | h3
            · refine Or.inr ?_
              rw [List.filterMap_append]
              exact List.mem_append_left _ h3
            · exfalso
              obtain ⟨q, hq, hqd⟩ := List.mem_filterMap.1 h3
              rcases f5 q hq ρ (aliasDst_mem hqd) with h4 | h4
              · have := hreg ρ hρ
                omega
              · exact htop (k3 ρ h4)
        · exact Or.inl (hS2 ρ h2)
      · rw [List.filterMap_append] at h1
        rcases List.mem_append.1 h1 with h1 | h1
        · refine Or.inr ?_
          rw [List.filterMap_append]
          exact List.mem_append_right _ h1
        · exfalso
          obtain ⟨q, hq, hqd⟩ := List.mem_filterMap.1 h1
          rcases hm q hq ρ (aliasDst_mem hqd) with h4 | h4
          · have := hreg ρ hρ
            omega
          · exact htop h4

/-- The ops of `+into-need`. -/
theorem _root_.Formalization.SkaModel.RunSpec.IntoL.opsV {N M axe : Nat} {ned nd : Need} {sibs : List (Bool × Need)} {C Mu : List Pole}
    (I : IntoL N M axe ned nd sibs C Mu) (hnd : (flattenNeed ned).Nodup) (hreg : ∀ z ∈ flattenNeed ned, z < N) :
    OpsV N (flattenNeed ned) (flattenNeed nd ++ flattenNeed (rollSibs sibs)) (C ++ Mu) := by
  obtain ⟨a, b, _⟩ := I.view hnd hreg
  obtain ⟨_, _, f3, f4, _⟩ := I.facts hnd hreg
  exact ⟨a, b, fun p hp z hz => ((f4 p hp).2 z hz).2, fun ρ hρ => (f3 ρ hρ).2⟩

/-! ## 2. One front as a step `FrontE` -/

/-- A register of the need, or a new one, is no proxy. -/
theorem unproxy_keepV {s : GenSf TM} (hok : StOK s) {ned : List Nat}
    (hnc : ∀ r ∈ ned, HoonMap.get s.g.cond r = none) {a : Nat} (ha : a ∈ ned ∨ s.g.re ≤ a) :
    unproxy s.g.cond a = a := by
  apply unproxy_fix
  rcases ha with ha | ha
  · exact hnc a ha
  · cases hg : HoonMap.get s.g.cond a with
    | none => rfl
    | some e =>
      have := (hok.cond a e hg).1
      omega

theorem map_selfV {α : Type} {f : α → α} : ∀ {l : List α}, (∀ a ∈ l, f a = a) → l.map f = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, h a (by simp), map_selfV (fun x hx => h x (by simp [hx]))]

/-- The ops of a front name no proxy. -/
theorem OpsV.ren {s : GenSf TM} {ned nw : List Nat} {K : List Pole} (hok : StOK s) (V : OpsV s.g.re ned nw K)
    (hnc : ∀ r ∈ ned, HoonMap.get s.g.cond r = none) : K.map (renPole (unproxy s.g.cond)) = K :=
  map_selfV (fun p hp => renPole_id _ p (fun z hz => unproxy_keepV hok hnc (V.regs p hp z hz)))

/-- **The front of the sure need at the block `o`** as a step `FrontE`, the entries `E` on both sides. -/
theorem OpsV.frontSure {s : GenSf TM} {gb : Gen TM} {o : Nat} {E : List (LazyEnt LS)} {ned nw : List Nat}
    {K : List Pole} (hok : StOK s) (P : Prep (at1 o K) s.g gb) (V : OpsV s.g.re ned nw K)
    (hnc : ∀ r ∈ ned, HoonMap.get s.g.cond r = none) :
    FrontE E E o ned nw s ⟨gb, s.soft, s.sofp⟩ := by
  have hcd : gb.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest
    exact e
  have hat : ∀ x, x = o → at1 o K x = K := fun x hx => by unfold at1; rw [if_pos hx]
  have hnat : ∀ x, x ≠ o → at1 o K x = [] := fun x hx => by unfold at1; rw [if_neg hx]
  refine ⟨rfl, rfl, hcd, fun x hx => ?_, fun x b hb => ?_, fun e _ => Iff.rfl, fun r hr => (V.nws r hr).symm⟩
  · show HoonMap.get gb.blocks x = none
    rw [P.blocks x, hx]; rfl
  · refine ⟨at1 o K x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show HoonMap.get gb.blocks x = _
      rw [P.blocks x, hb]; rfl
    · by_cases hx : x = o
      · rw [hat x hx, V.ren hok hnc]
        exact V.rd.mono (fun ρ h => Or.inl h)
      · rw [hnat x hx]
        exact RdOps.nil _
    · intro hx ρ hρ
      rw [hat x hx]
      exact V.cov ρ hρ
    · exact fun ρ h => Or.inl h
    · intro d hd
      by_cases hx : x = o
      · rw [hat x hx] at hd
        obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
        have hz := V.regs p hp d (aliasDst_mem hpd)
        exact ⟨hz.elim (fun h => Or.inr (Or.inl ⟨hx, h⟩)) Or.inl, unproxy_keepV hok hnc hz⟩
      · rw [hnat x hx] at hd
        exact absurd hd (by simp)
    · exact fun ρ h => Or.inr (Or.inr h)

/-- **The front of an entry at its block, which is no soft label**, as a step `FrontE` from the entry to the
entries `Eb` handed back at the block, with no sure side (any target `t`). -/
theorem OpsV.frontEnt {s : GenSf TM} {gb : Gen TM} {e : LazyEnt LS} {Eb : List (LazyEnt LS)} {nw : List Nat}
    {K : List Pole} (t : Nat) (hok : StOK s) (P : Prep (at1 e.o K) s.g gb)
    (V : OpsV s.g.re (flattenNeed e.sure.ned) nw K)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hns : HoonMap.get s.sofp e.o = none) (hEb : ∀ q ∈ Eb, q.o = e.o)
    (hEr : ∀ ρ, ρ ∈ nw ↔ ∃ q ∈ Eb, ρ ∈ flattenNeed q.sure.ned) :
    FrontE [e] Eb t [] [] s ⟨gb, s.soft, s.sofp⟩ := by
  have hcd : gb.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest
    exact e
  have hat : ∀ x, x = e.o → at1 e.o K x = K := fun x hx => by unfold at1; rw [if_pos hx]
  have hnat : ∀ x, x ≠ e.o → at1 e.o K x = [] := fun x hx => by unfold at1; rw [if_neg hx]
  have hin : ∀ ρ, ρ ∈ nw → EntsAt Eb e.o ρ := fun ρ h => by
    obtain ⟨q, hq, hρ⟩ := (hEr ρ).1 h
    exact ⟨q, hq, hEb q hq, hρ⟩
  refine ⟨rfl, rfl, hcd, fun x hx => ?_, fun x b hb => ?_, fun e' hs => ?_, fun r hr => by cases hr⟩
  · show HoonMap.get gb.blocks x = none
    rw [P.blocks x, hx]; rfl
  · refine ⟨at1 e.o K x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show HoonMap.get gb.blocks x = _
      rw [P.blocks x, hb]; rfl
    · by_cases hx : x = e.o
      · rw [hat x hx, V.ren hok hnc, hx]
        exact V.rd.mono (fun ρ h => Or.inr (hin ρ h))
      · rw [hnat x hx]
        exact RdOps.nil _
    · intro _ ρ hρ
      cases hρ
    · rintro ρ ⟨e', he', heo, hρ⟩
      have ee : e' = e := by simpa using he'
      rw [ee] at heo hρ
      rw [hat x heo.symm, ← heo]
      exact (V.cov ρ hρ).imp (hin ρ) id
    · intro d hd
      by_cases hx : x = e.o
      · rw [hat x hx] at hd
        obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
        have hz := V.regs p hp d (aliasDst_mem hpd)
        exact ⟨hz.elim (fun h => Or.inr (Or.inr ⟨e, by simp, hx.symm, h⟩)) Or.inl, unproxy_keepV hok hnc hz⟩
      · rw [hnat x hx] at hd
        exact absurd hd (by simp)
    · rintro ρ ⟨q, hq, hqo, hρ⟩
      exact (V.nws ρ ((hEr ρ).2 ⟨q, hq, hρ⟩)).elim
        (fun h => Or.inr (Or.inr ⟨e, by simp, (hEb q hq).symm.trans hqo, h⟩)) Or.inl
  · constructor
    · intro h
      rw [hEb e' h, hns] at hs
      cases hs
    · intro h
      have ee : e' = e := by simpa using h
      rw [ee, hns] at hs
      cases hs

/-! ## 3. The turns of the entries -/

/-- The step that changes nothing. -/
theorem VwG.idV (s : GenSf TM) (E : List (LazyEnt LS)) (t : Nat) (g : List Nat) : VwG s s E t g E t g :=
  ⟨fun F _ _ h' hh' r hr => by
      by_cases hg : r ∈ g
      · exact Or.inl hg
      · exact Or.inr ⟨hg, h', hh', hr⟩,
    fun F X _ _ _ _ hND hNS => ⟨hND, hNS⟩, fun F _ _ _ h0 => h0⟩

/-- **The turn of one entry in the spin of a gate** (`+split` 6611, `+into` 6522): from the state `s` to `s'`
the entry `e` gives the entries `P`.  `vw`: the three view clauses of the turn, with no sure side, at the
target `t` (the gate's new block).  The products are at the block of the entry or at new labels, and name
registers of the entry or new ones.  A label below the old `bo` that is soft behind was soft before (`was`), and
every label but that of the entry reads as before (`keep`); the soft calls and the proxies are as before. -/
structure Turn (t : Nat) (s s' : GenSf TM) (e : LazyEnt LS) (P : List (LazyEnt LS)) : Prop where
  vw : VwG s s' [e] t [] P t []
  bo : s.g.bo ≤ s'.g.bo
  re : s.g.re ≤ s'.g.re
  ent : ∀ q ∈ P, q.o < s'.g.bo ∧ (s.g.bo ≤ q.o ∨ q.o = e.o)
  regs : ∀ q ∈ P, ∀ r ∈ flattenNeed q.sure.ned, r < s'.g.re ∧ (s.g.re ≤ r ∨ r ∈ flattenNeed e.sure.ned)
  was : ∀ l, l < s.g.bo → (HoonMap.get s'.sofp l).isSome = true → (HoonMap.get s.sofp l).isSome = true
  keep : ∀ l, l < s.g.bo → l ≠ e.o → HoonMap.get s'.sofp l = HoonMap.get s.sofp l
  soft : s'.soft = s.soft
  cond : s'.g.cond = s.g.cond
  ok : StOK s'

/-- The turns of the entries `es`, one after another, with the products of each. -/
inductive Turns (t : Nat) : GenSf TM → GenSf TM → List (LazyEnt LS) → List (LazyEnt LS) → Prop
  | nil (s : GenSf TM) : Turns t s s [] []
  | cons {s s1 s' : GenSf TM} {e : LazyEnt LS} {P es Ps : List (LazyEnt LS)} (step : Turn t s s1 e P)
      (rest : Turns t s1 s' es Ps) : Turns t s s' (e :: es) (P ++ Ps)

/-- **The fold of the turns**: the three view clauses from the entries `es` to their products, with the entries
`R` and the sure registers `g` riding.  Each turn is framed by the entries not yet turned, the products so far
and `R` (`VwG.frame`), and the turns are put in a row (`VwG.then`).  The entries are at old labels, no two at
one label, on old registers, no register twice; `R` is apart from them. -/
theorem Turns.vw {t : Nat} {s s' : GenSf TM} {es Ps : List (LazyEnt LS)} (M : Turns t s s' es Ps) :
    ∀ (R : List (LazyEnt LS)) (g : List Nat),
    (∀ e ∈ es ++ R, e.o < s.g.bo) →
    (∀ e ∈ es ++ R, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) → (∀ r ∈ g, r < s.g.re) →
    es.Pairwise (fun a b => a.o ≠ b.o ∧ ∀ r ∈ flattenNeed a.sure.ned, r ∉ flattenNeed b.sure.ned) →
    (∀ e ∈ es, ∀ q ∈ R, ((HoonMap.get s.sofp e.o).isSome = true → q.o ≠ e.o) ∧
      ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed q.sure.ned) →
    (∀ e ∈ es, ∀ r ∈ flattenNeed e.sure.ned, r ∉ g) →
    VwG s s' (es ++ R) t g (Ps ++ R) t g := by
  induction M with
  | nil s =>
    intro R g _ _ _ _ _ _
    exact VwG.idV s _ t g
  | @cons s s1 s' e P es Ps step rest ih =>
    intro R g hlab hreg hg hnd hR hgE
    obtain ⟨hne, hnd'⟩ := List.pairwise_cons.1 hnd
    have he : e ∈ e :: es := List.mem_cons_self
    have hes : ∀ q, q ∈ es → q ∈ e :: es := fun q hq => List.mem_cons_of_mem _ hq
    have inL : ∀ q, q ∈ es ++ R → q ∈ (e :: es) ++ R := fun q hq => List.mem_cons_of_mem _ hq
    -- the turn of `e`, the others riding
    have A0 := step.vw.frame (es ++ R) g (fun q hq => hlab q (inL q hq))
      (fun q hq hs q' hq' => by
        have hq1 : q ∈ [e] := hq
        rw [List.mem_singleton.1 hq1] at hs ⊢
        rcases List.mem_append.1 hq' with h | h
        · exact fun h4 => (hne q' h).1 h4.symm
        · exact (hR e he q' h).1 hs)
      (fun q hq r hr => ⟨hreg q (inL q hq) r hr, fun hm => by
        rcases mem_sideRegs.1 hm with h | ⟨e0, he0, h⟩
        · cases h
        · rw [List.mem_singleton.1 he0] at h
          rcases List.mem_append.1 hq with h1 | h1
          · exact (hne q h1).2 r h hr
          · exact (hR e he q h1).2 r h hr⟩)
      (fun r hr => ⟨hg r hr, fun hm => by
        rcases mem_sideRegs.1 hm with h | ⟨e0, he0, h⟩
        · cases h
        · rw [List.mem_singleton.1 he0] at h
          exact hgE e he r h hr⟩)
    have A1 : VwG s s1 ((e :: es) ++ R) t g (es ++ (P ++ R)) t g :=
      A0.congrB (fun x => by simp only [List.mem_append]; exact or_left_comm) (fun r => Iff.rfl)
    -- the other turns, the products of `e` riding
    have B := ih (P ++ R) g
      (fun q hq => by
        rcases List.mem_append.1 hq with h | h
        · exact Nat.lt_of_lt_of_le (hlab q (List.mem_append_left _ (hes q h))) step.bo
        · rcases List.mem_append.1 h with h | h
          · exact (step.ent q h).1
          · exact Nat.lt_of_lt_of_le (hlab q (List.mem_append_right _ h)) step.bo)
      (fun q hq r hr => by
        rcases List.mem_append.1 hq with h | h
        · exact Nat.lt_of_lt_of_le (hreg q (List.mem_append_left _ (hes q h)) r hr) step.re
        · rcases List.mem_append.1 h with h | h
          · exact (step.regs q h r hr).1
          · exact Nat.lt_of_lt_of_le (hreg q (List.mem_append_right _ h) r hr) step.re)
      (fun r hr => Nat.lt_of_lt_of_le (hg r hr) step.re)
      hnd'
      (fun e' he' q hq => by
        rcases List.mem_append.1 hq with h | h
        · refine ⟨fun _ => ?_, fun r hr hin => ?_⟩
          · rcases (step.ent q h).2 with h1 | h1
            · have := hlab e' (List.mem_append_left _ (hes e' he'))
              omega
            · rw [h1]
              exact (hne e' he').1
          · rcases (step.regs q h r hin).2 with h1 | h1
            · have := hreg e' (List.mem_append_left _ (hes e' he')) r hr
              omega
            · exact (hne e' he').2 r h1 hr
        · exact ⟨fun hs => (hR e' (hes e' he') q h).1
            (step.was e'.o (hlab e' (List.mem_append_left _ (hes e' he'))) hs), (hR e' (hes e' he') q h).2⟩)
      (fun e' he' => hgE e' (hes e' he'))
    have C := A1.then B step.bo step.re
      (fun q hq => by
        rcases List.mem_append.1 hq with h | h
        · exact Or.inr ⟨q, List.mem_append_left _ (hes q h), rfl⟩
        · rcases List.mem_append.1 h with h | h
          · rcases (step.ent q h).2 with h1 | h1
            · exact Or.inl h1
            · exact Or.inr ⟨e, List.mem_append_left _ he, h1.symm⟩
          · exact Or.inr ⟨q, List.mem_append_right _ h, rfl⟩)
      step.was
      (fun r hr => by
        rcases mem_sideRegs.1 hr with h | ⟨q, hq, h⟩
        · exact Or.inr (mem_sideRegs.2 (Or.inl h))
        · rcases List.mem_append.1 hq with h1 | h1
          · exact Or.inr (mem_sideRegs.2 (Or.inr ⟨q, List.mem_append_left _ (hes q h1), h⟩))
          · rcases List.mem_append.1 h1 with h1 | h1
            · rcases (step.regs q h1 r h).2 with h2 | h2
              · exact Or.inl h2
              · exact Or.inr (mem_sideRegs.2 (Or.inr ⟨e, List.mem_append_left _ he, h2⟩))
            · exact Or.inr (mem_sideRegs.2 (Or.inr ⟨q, List.mem_append_right _ h1, h⟩)))
    exact C.congrB (fun x => by simp only [List.mem_append]; rw [or_assoc]; exact or_left_comm)
      (fun r => Iff.rfl)

/-- **From the spin to the turns**, for any gate `f` of the spin (`splitEntS`, `intoEntS axe`) and any proof
of the turn of one entry.  The turn of an entry is asked in the state `s1` it is reached in, of which is
known, against the state `s0` before the turns: it is well formed, the soft calls and the proxies are as at
`s0`, the counters are not below, and the label of the entry reads as at `s0`. -/
theorem spin_turns {f : LazyEnt LS → CMS TM (List (LazyEnt LS) × List (LazyEnt LS))} {t : Nat}
    {s0 : GenSf TM} : ∀ (es : List (LazyEnt LS)) {s s' : GenSf TM} {hs ts : List (List (LazyEnt LS))},
    spinSplit f es s = some ((hs, ts), s') →
    StOK s → s.soft = s0.soft → s.g.cond = s0.g.cond → s0.g.bo ≤ s.g.bo → s0.g.re ≤ s.g.re →
    (∀ e ∈ es, HoonMap.get s.sofp e.o = HoonMap.get s0.sofp e.o) →
    (∀ e ∈ es, e.o < s0.g.bo) → (es.map (·.o)).Nodup →
    (∀ e ∈ es, ∀ s1 s2 b c, StOK s1 → s1.soft = s0.soft → s1.g.cond = s0.g.cond →
      s0.g.bo ≤ s1.g.bo → s0.g.re ≤ s1.g.re → HoonMap.get s1.sofp e.o = HoonMap.get s0.sofp e.o →
      f e s1 = some ((b, c), s2) → Turn t s1 s2 e (b ++ c)) →
    ∃ Ps, Turns t s s' es Ps ∧ ∀ q, q ∈ Ps ↔ q ∈ hs.flatten ∨ q ∈ ts.flatten
  | [], s, s', hs, ts, h, _, _, _, _, _, _, _, _, _ => by
    have h' : some ((([] : List (List (LazyEnt LS))), ([] : List (List (LazyEnt LS)))), s) =
        some ((hs, ts), s') := h
    cases h'
    exact ⟨[], Turns.nil s, fun q => by simp⟩
  | e :: es, s, s', hs, ts, h, hok, hso, hcd, hbo, hre, hlab, hlt, hnd, hstep => by
    have h0 : (f e >>= fun bc => spinSplit f es >>= fun r =>
        (pure (bc.1 :: r.1, bc.2 :: r.2) : CMS TM _)) s = some ((hs, ts), s') := h
    obtain ⟨⟨b, c⟩, s1, h1, h⟩ := bind_some h0
    obtain ⟨⟨bs, cs⟩, s2, h2, h⟩ := bind_some h
    have h' : some ((b :: bs, c :: cs), s2) = some ((hs, ts), s') := h
    cases h'
    have T := hstep e List.mem_cons_self s s1 b c hok hso hcd hbo hre (hlab e List.mem_cons_self) h1
    have hnd2 : (e.o :: es.map (·.o)).Nodup := hnd
    obtain ⟨hne, hnd'⟩ := List.nodup_cons.1 hnd2
    obtain ⟨Ps, M, hPs⟩ := spin_turns es h2 T.ok (T.soft.trans hso) (T.cond.trans hcd)
      (Nat.le_trans hbo T.bo) (Nat.le_trans hre T.re)
      (fun e' he' => by
        have h3 : e'.o ≠ e.o := fun h4 => hne (List.mem_map.2 ⟨e', he', h4⟩)
        rw [T.keep e'.o (Nat.lt_of_lt_of_le (hlt e' (List.mem_cons_of_mem _ he')) hbo) h3]
        exact hlab e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hlt e' (List.mem_cons_of_mem _ he')) hnd'
      (fun e' he' => hstep e' (List.mem_cons_of_mem _ he'))
    refine ⟨(b ++ c) ++ Ps, Turns.cons T M, fun q => ?_⟩
    simp only [List.flatten_cons, List.mem_append, hPs q]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-! ## 4. The entries that are no soft labels, the sure step, the gates -/

theorem entIf_memV {o : Nat} {w : LazyWay} {sur : Sure LS} {q : LazyEnt LS} (h : q ∈ entIf o w sur) :
    q.o = o ∧ q.sure = sur := by
  unfold entIf at h
  split at h
  · exact absurd h List.not_mem_nil
  · rw [List.mem_singleton.1 h]
    exact ⟨rfl, rfl⟩

theorem entIf_regsV (o : Nat) (w : LazyWay) (sur : Sure LS) (ρ : Nat) :
    ρ ∈ flattenNeed sur.ned ↔ ∃ q ∈ entIf o w sur, ρ ∈ flattenNeed q.sure.ned := by
  constructor
  · intro h
    refine ⟨⟨o, w, sur⟩, ?_, h⟩
    unfold entIf
    cases he : sureEmpty sur with
    | true =>
      rw [sureEmpty_ned he] at h
      exact absurd h (by simp [flattenNeed])
    | false => simp
  · rintro ⟨q, hq, h⟩
    rw [(entIf_memV hq).2] at h
    exact h

/-- The registers of the two entries that a turn at a block hands back. -/
theorem entIf2_regsV (o : Nat) (w : LazyWay) (a b : Sure LS) (ρ : Nat) :
    ρ ∈ flattenNeed a.ned ++ flattenNeed b.ned ↔
      ∃ q ∈ entIf o w a ++ entIf o w b, ρ ∈ flattenNeed q.sure.ned := by
  constructor
  · intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨q, hq, hρ⟩ := (entIf_regsV o w a ρ).1 h
      exact ⟨q, List.mem_append_left _ hq, hρ⟩
    · obtain ⟨q, hq, hρ⟩ := (entIf_regsV o w b ρ).1 h
      exact ⟨q, List.mem_append_right _ hq, hρ⟩
  · rintro ⟨q, hq, hρ⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ ((entIf_regsV o w a ρ).2 ⟨q, hq, hρ⟩)
    · exact List.mem_append_right _ ((entIf_regsV o w b ρ).2 ⟨q, hq, hρ⟩)

/-- **The turn of an entry at a block that is no soft label**, from the ops of its front. -/
theorem Turn.ofOps {s : GenSf TM} {gb : Gen TM} {e : LazyEnt LS} {Eb : List (LazyEnt LS)} {nw : List Nat}
    {K : List Pole} (t : Nat) (hok : StOK s) (hok' : StOK ⟨gb, s.soft, s.sofp⟩)
    (P : Prep (at1 e.o K) s.g gb) (V : OpsV s.g.re (flattenNeed e.sure.ned) nw K)
    (hnc : ∀ r ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond r = none)
    (hns : HoonMap.get s.sofp e.o = none) (heo : e.o < s.g.bo) (hEb : ∀ q ∈ Eb, q.o = e.o)
    (hEr : ∀ ρ, ρ ∈ nw ↔ ∃ q ∈ Eb, ρ ∈ flattenNeed q.sure.ned) (hlt : ∀ ρ ∈ nw, ρ < gb.re) :
    Turn t s ⟨gb, s.soft, s.sofp⟩ e Eb := by
  have hbo : gb.bo = s.g.bo := by
    have e := congrArg (fun g : Gen TM => g.bo) P.rest
    exact e
  have hcd : gb.cond = s.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest
    exact e
  refine ⟨?_, Nat.le_of_eq hbo.symm, P.re_le, fun q hq => ⟨?_, Or.inr (hEb q hq)⟩, fun q hq r hr => ?_,
    fun l _ h => h, fun l _ _ => rfl, rfl, hcd, hok'⟩
  · exact VwG.ofFront2 (V.frontEnt t hok P hnc hns hEb hEr)
      (fun k b hb => by
        cases hp : HoonMap.get s.sofp k with
        | none => rfl
        | some p =>
          have := (hok.soft.lab k p hp).2
          rw [hb] at this; cases this)
      (StOK.vargs hok)
      (fun c e y hc hy => unproxy_lt hok (hok.soft.req c e hc y hy).1)
      (fun F _ c e' y _ _ h => (List.not_mem_nil h).elim)
  · show q.o < gb.bo
    rw [hEb q hq, hbo]
    exact heo
  · have h1 := (hEr r).2 ⟨q, hq, hr⟩
    exact ⟨hlt r h1, (V.nws r h1).symm⟩

/-- **The turn of an entry of `+split` at a block that is no soft label** (`splitEnt`, Hoon 6611): its sure
need is split at its own block by `+split-sure`. -/
theorem Turn.splitPlain {s : GenSf TM} {gb : Gen TM} {e : LazyEnt LS} {sh st : Sure LS} (t : Nat)
    (hok : StOK s) (hs : splitSure e.sure e.o s.g = some ((sh, st), gb))
    (hlax : laxIn false e.sure.ned = true) (hnd : (flattenNeed e.sure.ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed e.sure.ned, x < s.g.re)
    (hnc : ∀ x ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond x = none)
    (hto : HoonMap.get s.sofp e.o = none) (hts : HoonMap.get s.soft e.o = none)
    (hpo : ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ e.o ∧ c.last ≠ e.o) (heo : e.o < s.g.bo) :
    Turn t s ⟨gb, s.soft, s.sofp⟩ e (entIf e.o e.way sh ++ entIf e.o e.way st) := by
  -- `split_step` speaks of runs (a library); the facts taken from it here do not
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨K, S, _, P, hok', _, hlt', _, _⟩ := split_step (libS := Formalization.SkaModel.Comp.libRow)
    (gul := A 0) hok hs hlax hnd hlt hnc hto hts hpo
  exact Turn.ofOps t hok hok' P S.opsV hnc hto heo
    (fun q hq => (List.mem_append.1 hq).elim (fun h => (entIf_memV h).1) (fun h => (entIf_memV h).1))
    (entIf2_regsV e.o e.way sh st) hlt'

/-- **The turn of an entry of `+into` at a block that is no soft label** (`intoEnt`, Hoon 6522). -/
theorem Turn.intoPlain {s : GenSf TM} {gb : Gen TM} {e : LazyEnt LS} {axe : Nat} {sd sr : Sure LS} (t : Nat)
    (hok : StOK s) (hs : intoSure axe e.sure e.o s.g = some ((sd, sr), gb))
    (hlax : laxIn false e.sure.ned = true) (hnd : (flattenNeed e.sure.ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed e.sure.ned, x < s.g.re)
    (hnc : ∀ x ∈ flattenNeed e.sure.ned, HoonMap.get s.g.cond x = none)
    (hto : HoonMap.get s.sofp e.o = none) (hts : HoonMap.get s.soft e.o = none)
    (hpo : ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ e.o ∧ c.last ≠ e.o) (heo : e.o < s.g.bo) :
    Turn t s ⟨gb, s.soft, s.sofp⟩ e (entIf e.o e.way sd ++ entIf e.o e.way sr) := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨_, _, hok', _, hlt', _, _⟩ := into_step (libS := Formalization.SkaModel.Comp.libRow)
    (gul := A 0) hok hs hlax hnd hlt hnc hto hts hpo
  obtain ⟨lr, _, _, hn⟩ := intoSure_some hs
  obtain ⟨_, sibs, C, Mu, I, enr, P0⟩ := intoNeed_specL hn hok.nodrop hnd hlt
  have P : Prep (at1 e.o (C ++ Mu)) s.g gb := P0
  have V := I.opsV hnd hlt
  rw [← enr] at V
  exact Turn.ofOps t hok hok' P V hnc hto heo
    (fun q hq => (List.mem_append.1 hq).elim (fun h => (entIf_memV h).1) (fun h => (entIf_memV h).1))
    (entIf2_regsV e.o e.way sd sr) (fun ρ hρ => (hlt' ρ hρ).1)

/-- **The sure step of a gate**: the front of the sure need at the new block `[~ ~ %hop th]`, the entries `E`
riding. -/
theorem VwG.sureOps {s : GenSf TM} {th : Jmp} {gb : Gen TM} {E : List (LazyEnt LS)} {ned nw : List Nat}
    {K : List Pole} (hok : StOK s) (hok1 : StOK (hopS s th)) (ht : th.there < s.g.bo)
    (P : Prep (at1 s.g.bo K) (hopS s th).g gb) (V : OpsV s.g.re ned nw K)
    (hnc : ∀ r ∈ ned, HoonMap.get s.g.cond r = none) :
    VwG (hopS s th) ⟨gb, s.soft, s.sofp⟩ E s.g.bo ned E s.g.bo nw :=
  VwG.ofFront2 (OpsV.frontSure (s := hopS s th) (E := E) hok1 P V hnc)
    (fun k b hb => by
      cases hp : HoonMap.get (hopS s th).sofp k with
      | none => rfl
      | some p =>
        have := (hok1.soft.lab k p hp).2
        rw [hb] at this; cases this)
    (StOK.vargs hok1)
    (fun c e y hc hy => unproxy_lt hok1 (hok1.soft.req c e hc y hy).1)
    (fun F _ c e y hc _ _ => hop_noReach hok ht _ (hok.key_lt hc))

theorem pairwise_andV {α : Type} {R S : α → α → Prop} : ∀ {l : List α}, l.Pairwise R → l.Pairwise S →
    l.Pairwise (fun a b => R a b ∧ S a b)
  | [], _, _ => List.Pairwise.nil
  | a :: l, h1, h2 => by
    obtain ⟨a1, b1⟩ := List.pairwise_cons.1 h1
    obtain ⟨a2, b2⟩ := List.pairwise_cons.1 h2
    exact List.pairwise_cons.2 ⟨fun b hb => ⟨a1 b hb, a2 b hb⟩, pairwise_andV b1 b2⟩

theorem nodup_flatMap_pwV {α β : Type} (f : α → List β) : ∀ (l : List α), (l.flatMap f).Nodup →
    (∀ a ∈ l, (f a).Nodup) ∧ l.Pairwise (fun a b => ∀ x ∈ f a, x ∉ f b)
  | [], _ => ⟨fun a ha => (by cases ha), List.Pairwise.nil⟩
  | a :: l, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 h
    obtain ⟨i1, i2⟩ := nodup_flatMap_pwV f l n2
    refine ⟨fun b hb => ?_, List.pairwise_cons.2 ⟨fun b hb x hx hxb => ?_, i2⟩⟩
    · rcases List.mem_cons.1 hb with e | hb
      · rw [e]; exact n1
      · exact i1 b hb
    · exact n3 x hx x (List.mem_flatMap.2 ⟨b, hb, hxb⟩) rfl

theorem nodup_map_pwV {α : Type} (f : α → Nat) : ∀ (l : List α), (l.map f).Nodup →
    l.Pairwise (fun a b => f a ≠ f b)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    rw [List.map_cons] at h
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    exact List.pairwise_cons.2 ⟨fun b hb e => h1 (by rw [e]; exact List.mem_map.2 ⟨b, hb, rfl⟩),
      nodup_map_pwV f l h2⟩

/-- The registers of the need of a goal, part by part: none twice in the sure need, none twice in an entry, no
two entries share one, no entry shares one with the sure need. -/
theorem goal_partsV {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (G : GoalN s laz th) :
    (flattenNeed laz.sure.ned).Nodup ∧ (∀ e ∈ laz.ents, (flattenNeed e.sure.ned).Nodup) ∧
    laz.ents.Pairwise (fun a b => ∀ r ∈ flattenNeed a.sure.ned, r ∉ flattenNeed b.sure.ned) ∧
    (∀ e ∈ laz.ents, ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed laz.sure.ned) := by
  have h0 : (flattenNeed laz.sure.ned ++ laz.ents.flatMap fun e => flattenNeed e.sure.ned).Nodup := by
    have h := G.nodup
    rw [lazyRegs_eq] at h
    have e2 : Formalization.SkaModel.RunSpec.regsOf (entries (A 0) laz whole) =
        laz.ents.flatMap fun e => flattenNeed e.sure.ned := by
      rw [entries_entReq]
      unfold Formalization.SkaModel.RunSpec.regsOf
      rw [List.flatMap_map]
      rfl
    rw [e2] at h
    exact h
  obtain ⟨ndS, ndE, ndSE⟩ := List.nodup_append.1 h0
  obtain ⟨ndEach, pwE⟩ := nodup_flatMap_pwV (fun e : LazyEnt LS => flattenNeed e.sure.ned) laz.ents ndE
  exact ⟨ndS, ndEach, pwE, fun e he r hr hin => ndSE r hin r (List.mem_flatMap.2 ⟨e, he, hr⟩) rfl⟩

/-- **The gate, assembled**: the hop block, the sure step, the turns of the entries.  `f` is the gate of the
spin, `K` the ops of the sure step, `nw` the registers of the two sure needs handed back; `hstep` is the turn
of an entry, asked in the state it is reached in, against the state `s1` before the gate. -/
theorem VwG.gateOf {f : LazyEnt LS → CMS TM (List (LazyEnt LS) × List (LazyEnt LS))}
    {s1 s2 : GenSf TM} {laz : Lazy LS} {th : Jmp} {gA : Gen TM} {K : List Pole} {nw : List Nat}
    {hs ts : List (List (LazyEnt LS))}
    (hok : StOK s1) (G : GoalN s1 laz th) (hkeys : KeysOK laz)
    (P : Prep (at1 s1.g.bo K) (hopS s1 th).g gA) (V : OpsV s1.g.re (flattenNeed laz.sure.ned) nw K)
    (hokA : StOK ⟨gA, s1.soft, s1.sofp⟩) (hlt : ∀ r ∈ nw, r < gA.re)
    (hspin : spinSplit f laz.ents ⟨gA, s1.soft, s1.sofp⟩ = some ((hs, ts), s2))
    (hstep : ∀ e ∈ laz.ents, ∀ sx sy b c, StOK sx → sx.soft = s1.soft → sx.g.cond = s1.g.cond →
      s1.g.bo < sx.g.bo → s1.g.re ≤ sx.g.re → HoonMap.get sx.sofp e.o = HoonMap.get s1.sofp e.o →
      f e sx = some ((b, c), sy) → Turn s1.g.bo sx sy e (b ++ c)) :
    ∃ Ps, (∀ q, q ∈ Ps ↔ q ∈ hs.flatten ∨ q ∈ ts.flatten) ∧
      VwG s1 s2 laz.ents th.there (flattenNeed laz.sure.ned) Ps s1.g.bo nw := by
  obtain ⟨bt, hbt, _⟩ := G.th_blk
  have ht : th.there < s1.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s1 th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, G.th_args]) (by simp [finTargets]; exact G.th_soft)
  have hbA : gA.bo = s1.g.bo + 1 := by
    have e := congrArg (fun g : Gen TM => g.bo) P.rest
    exact e
  have hcA : gA.cond = s1.g.cond := by
    have e := congrArg (fun g : Gen TM => g.cond) P.rest
    exact e
  have hrA : s1.g.re ≤ gA.re := P.re_le
  have hE : ∀ e ∈ laz.ents, e.o < s1.g.bo := fun e he =>
    EntAt.lt hok (G.ent (entReq e) (List.mem_map.2 ⟨e, he, rfl⟩))
  have hinS : ∀ r ∈ flattenNeed laz.sure.ned, r ∈ lazyRegs laz := fun r hr => mem_lazyRegs.2 (Or.inl hr)
  have hinE : ∀ e ∈ laz.ents, ∀ r ∈ flattenNeed e.sure.ned, r ∈ lazyRegs laz := fun e he r hr =>
    mem_lazyRegs.2 (Or.inr ⟨entReq e, List.mem_map.2 ⟨e, he, rfl⟩, hr⟩)
  obtain ⟨_, _, pwE, hgE⟩ := goal_partsV G
  have hkeys' : (laz.ents.map (·.o)).Nodup := by
    have h := hkeys
    unfold KeysOK at h
    rw [entries_entReq, List.map_map] at h
    exact h
  have hnd := pairwise_andV (nodup_map_pwV (fun e : LazyEnt LS => e.o) laz.ents hkeys') pwE
  -- the sure step
  have hS : VwG (hopS s1 th) ⟨gA, s1.soft, s1.sofp⟩ laz.ents s1.g.bo (flattenNeed laz.sure.ned) laz.ents
      s1.g.bo nw := VwG.sureOps hok hok1 ht P V (fun r hr => G.ncond r (hinS r hr))
  -- the turns
  obtain ⟨Ps, M, hPs⟩ := spin_turns (t := s1.g.bo) (s0 := ⟨gA, s1.soft, s1.sofp⟩) laz.ents hspin hokA rfl rfl
    (Nat.le_refl _) (Nat.le_refl _) (fun e _ => rfl)
    (fun e he => by
      show e.o < gA.bo
      rw [hbA]
      exact Nat.lt_succ_of_lt (hE e he)) hkeys'
    (fun e he sx sy b c h1 h2 h3 h4 h5 h6 h7 =>
      hstep e he sx sy b c h1 h2 (h3.trans hcA)
        (by
          have h4' : gA.bo ≤ sx.g.bo := h4
          omega)
        (Nat.le_trans hrA h5) h6 h7)
  have C0 := M.vw [] nw
    (fun e he => by
      rw [List.append_nil] at he
      show e.o < gA.bo
      rw [hbA]
      exact Nat.lt_succ_of_lt (hE e he))
    (fun e he r hr => by
      rw [List.append_nil] at he
      exact Nat.lt_of_lt_of_le (G.regs r (hinE e he r hr)) hrA)
    hlt hnd (fun e _ q hq => by cases hq)
    (fun e he r hr hin => by
      rcases V.nws r hin with h | h
      · exact hgE e he r hr h
      · have := G.regs r (hinE e he r hr)
        omega)
  rw [List.append_nil, List.append_nil] at C0
  have A := VwG.emitHop (g := flattenNeed laz.sure.ned) hok G.th_args ht hE
  have AB := A.then hS (Nat.le_succ _) (Nat.le_refl _) (fun q hq => Or.inr ⟨q, hq, rfl⟩) (fun l _ h => h)
    (fun r hr => Or.inr hr)
  refine ⟨Ps, hPs, AB.then C0 (by show s1.g.bo ≤ gA.bo; omega) hrA (fun q hq => Or.inr ⟨q, hq, rfl⟩)
    (fun l _ h => h) (fun r hr => ?_)⟩
  rcases mem_sideRegs.1 hr with h | ⟨q, hq, h⟩
  · rcases V.nws r h with h1 | h1
    · exact Or.inr (mem_sideRegs.2 (Or.inl h1))
    · exact Or.inl h1
  · exact Or.inr (mem_sideRegs.2 (Or.inr ⟨q, hq, h⟩))

/-- `+split` (Hoon 6611) in parts: the hop block, `+split-sure` of the sure need at it, the spin. -/
theorem splitLS_parts {s s' : GenSf TM} {nex : NextL LS} {hed tel : Lazy LS} {o : Nat}
    (h : splitLS nex s = some ((hed, tel, o), s')) (hok : StOK s) :
    o = s.g.bo ∧ ∃ g1 hs ts,
      splitSure nex.laz.sure s.g.bo (hopS s nex.th).g = some ((hed.sure, tel.sure), g1) ∧
      spinSplit splitEntS nex.laz.ents ⟨g1, s.soft, s.sofp⟩ = some ((hs, ts), s') ∧
      hed.ents = hs.flatten ∧ tel.ents = ts.flatten := by
  unfold splitLS at h
  obtain ⟨o1, s1, he, h⟩ := bind_some h
  rw [emit_eq s _ hok.nodrop] at he
  cases he
  obtain ⟨⟨hd, tl⟩, s2, hl, h⟩ := bind_some h
  have h' : some ((hd, tl, s.g.bo), s2) = some ((hed, tel, o), s') := h
  cases h'
  unfold splitLoopS at hl
  obtain ⟨⟨sh, st⟩, s3, h1, hl⟩ := bind_some hl
  obtain ⟨g1, hg, rfl⟩ := liftS_some h1
  have hl : (if nex.laz.ents.isEmpty = true then
        (pure ((⟨sh, []⟩ : Lazy LS), (⟨st, []⟩ : Lazy LS)) : CMS TM (Lazy LS × Lazy LS))
      else (spinSplit splitEntS nex.laz.ents >>= fun r =>
        (pure ((⟨sh, r.1.flatten⟩ : Lazy LS), (⟨st, r.2.flatten⟩ : Lazy LS)) : CMS TM _)))
      (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = some ((hed, tel), s') := hl
  by_cases hE : nex.laz.ents.isEmpty = true
  · rw [if_pos hE] at hl
    have hl' : some (((⟨sh, []⟩ : Lazy LS), (⟨st, []⟩ : Lazy LS)),
        (⟨g1, s.soft, s.sofp⟩ : GenSf TM)) = some ((hed, tel), s') := hl
    cases hl'
    have he0 : nex.laz.ents = [] := List.isEmpty_iff.1 hE
    refine ⟨rfl, g1, [], [], hg, ?_, rfl, rfl⟩
    rw [he0]
    rfl
  · rw [if_neg hE] at hl
    have hl2 : (spinSplit splitEntS nex.laz.ents >>= fun r =>
        (pure ((⟨sh, r.1.flatten⟩ : Lazy LS), (⟨st, r.2.flatten⟩ : Lazy LS)) : CMS TM _))
        (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = some ((hed, tel), s') := hl
    obtain ⟨⟨hs, ts⟩, s4, h2, hl⟩ := bind_some hl2
    have hl' : some (((⟨sh, hs.flatten⟩ : Lazy LS), (⟨st, ts.flatten⟩ : Lazy LS)), s4) =
        some ((hed, tel), s') := hl
    cases hl'
    exact ⟨rfl, g1, hs, ts, hg, h2, rfl, rfl⟩

/-- `+into` (Hoon 6522) in parts: the hop block, `+into-sure` of the sure need at it, the spin. -/
theorem intoLS_parts {axe : Nat} {s s' : GenSf TM} {nex : NextL LS} {don rcp : Lazy LS} {o : Nat}
    (h : intoLS nex axe s = some ((don, rcp, o), s')) (hok : StOK s) :
    o = s.g.bo ∧ ∃ g1 hs ts,
      intoSure axe nex.laz.sure s.g.bo (hopS s nex.th).g = some ((don.sure, rcp.sure), g1) ∧
      spinSplit (intoEntS axe) nex.laz.ents ⟨g1, s.soft, s.sofp⟩ = some ((hs, ts), s') ∧
      don.ents = hs.flatten ∧ rcp.ents = ts.flatten := by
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
    refine ⟨rfl, g1, [], [], hg, ?_, rfl, rfl⟩
    rw [he0]
    rfl
  · rw [if_neg hE] at hl
    have hl2 : (spinSplit (intoEntS axe) nex.laz.ents >>= fun r =>
        (pure ((⟨sh, r.1.flatten⟩ : Lazy LS), (⟨st, r.2.flatten⟩ : Lazy LS)) : CMS TM _))
        (⟨g1, s.soft, s.sofp⟩ : GenSf TM) = some ((don, rcp), s') := hl
    obtain ⟨⟨hs, ts⟩, s4, h2, hl⟩ := bind_some hl2
    have hl' : some (((⟨sh, hs.flatten⟩ : Lazy LS), (⟨st, ts.flatten⟩ : Lazy LS)), s4) =
        some ((don, rcp), s') := hl
    cases hl'
    exact ⟨rfl, g1, hs, ts, hg, h2, rfl, rfl⟩

/-- **The view law of `+split`, the turn of an entry at a soft label given** (`hsoft`: the turn of
`+soft-split`, track V).  The entries that are no soft labels are turned here. -/
theorem VwG.splitOf {s1 s2 : GenSf TM} {laz hed tel : Lazy LS} {th : Jmp} {o : Nat}
    (hok : StOK s1) (G : GoalN s1 laz th) (hlax : laxOK laz = true) (hkeys : KeysOK laz)
    (h1 : splitLS ⟨laz, th⟩ s1 = some ((hed, tel, o), s2))
    (hsoft : ∀ e ∈ laz.ents, (HoonMap.get s1.sofp e.o).isSome = true → ∀ sx sy b c, StOK sx →
      sx.soft = s1.soft → sx.g.cond = s1.g.cond → s1.g.bo < sx.g.bo → s1.g.re ≤ sx.g.re →
      HoonMap.get sx.sofp e.o = HoonMap.get s1.sofp e.o →
      softSplit e sx = some ((b, c), sy) → Turn s1.g.bo sx sy e (b ++ c)) :
    VwG s1 s2 laz.ents th.there (flattenNeed laz.sure.ned) (hed.ents ++ tel.ents) o
      (flattenNeed hed.sure.ned ++ flattenNeed tel.sure.ned) := by
  obtain ⟨rfl, g1, hs, ts, hsure, hspin, eh, et⟩ := splitLS_parts h1 hok
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨bt, hbt, _⟩ := G.th_blk
  have ht : th.there < s1.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s1 th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, G.th_args]) (by simp [finTargets]; exact G.th_soft)
  obtain ⟨lx0, lxe⟩ := laxOK_iff.1 hlax
  have hE : ∀ e ∈ laz.ents, e.o < s1.g.bo := fun e he =>
    EntAt.lt hok (G.ent (entReq e) (List.mem_map.2 ⟨e, he, rfl⟩))
  have hinS : ∀ r ∈ flattenNeed laz.sure.ned, r ∈ lazyRegs laz := fun r hr => mem_lazyRegs.2 (Or.inl hr)
  have hinE : ∀ e ∈ laz.ents, ∀ r ∈ flattenNeed e.sure.ned, r ∈ lazyRegs laz := fun e he r hr =>
    mem_lazyRegs.2 (Or.inr ⟨entReq e, List.mem_map.2 ⟨e, he, rfl⟩, hr⟩)
  obtain ⟨ndS, ndEach, _, _⟩ := goal_partsV G
  -- the sure need at the new block
  obtain ⟨K, S, _, P, hokA, _, hltA, _, _⟩ := split_step (libS := Formalization.SkaModel.Comp.libRow)
    (gul := A 0) (s := hopS s1 th) hok1 hsure lx0 ndS (fun x hx => G.regs x (hinS x hx))
    (fun x hx => G.ncond x (hinS x hx)) (hok.sofp_none (Nat.le_refl _)) (hok.soft_none (Nat.le_refl _))
    (fun o' c hc => by
      have h3 := hok.plain_lt (o := o') (c := c) hc
      have h4 := hok.last_lt (o := o') (c := c) hc
      show c.plain ≠ s1.g.bo ∧ c.last ≠ s1.g.bo
      omega)
  obtain ⟨Ps, hPs, W⟩ := VwG.gateOf (f := splitEntS) hok G hkeys P S.opsV hokA hltA hspin
    (fun e he sx sy b c kx ksoft kcond kbo kre ksofp hf => by
      cases hp : HoonMap.get s1.sofp e.o with
      | none =>
        have hn : HoonMap.get sx.sofp e.o = none := by rw [ksofp, hp]
        obtain ⟨sh, st, gx, hsp, rfl, rfl, rfl⟩ := splitEntS_plain hf hn
        have hre := G.own.ent (entReq e) (List.mem_map.2 ⟨e, he, rfl⟩)
        exact Turn.splitPlain s1.g.bo kx hsp (lxe e he) (ndEach e he)
          (fun x hx => Nat.lt_of_lt_of_le (G.regs x (hinE e he x hx)) kre)
          (fun x hx => by rw [kcond]; exact G.ncond x (hinE e he x hx)) hn
          (by rw [ksoft]; exact EntAt.soft_none hok (G.ent (entReq e) (List.mem_map.2 ⟨e, he, rfl⟩)))
          (fun o' c hc => by
            rw [ksoft] at hc
            exact ⟨(hre o' c hc).2.1.symm, (hre o' c hc).1.symm⟩)
          (Nat.lt_trans (hE e he) kbo)
      | some p =>
        have hsm : HoonMap.get sx.sofp e.o = some p := by rw [ksofp, hp]
        have hf' : softSplit e sx = some ((b, c), sy) := by
          unfold splitEntS at hf
          obtain ⟨sof, sz, e1, e2⟩ := bind_some hf
          have e1' : some (HoonMap.get sx.sofp e.o, sx) = some (sof, sz) := e1
          rw [hsm] at e1'
          cases e1'
          exact e2
        exact hsoft e he (by rw [hp]; rfl) sx sy b c kx ksoft kcond kbo kre ksofp hf')
  exact W.congrB (fun q => by rw [eh, et, List.mem_append]; exact (hPs q).symm) (fun r => Iff.rfl)

/-- **The view law of `+split`** (Hoon 6611) for a need with no entry at a soft label: the three view clauses
between the side of the need at `then.nex` and the side of the two halves at the new block. -/
theorem VwG.split {s1 s2 : GenSf TM} {laz hed tel : Lazy LS} {th : Jmp} {o : Nat}
    (hok : StOK s1) (G : GoalN s1 laz th) (hlax : laxOK laz = true) (hkeys : KeysOK laz)
    (hN : NoSoftEnt s1 laz)
    (h1 : splitLS ⟨laz, th⟩ s1 = some ((hed, tel, o), s2)) :
    VwG s1 s2 laz.ents th.there (flattenNeed laz.sure.ned) (hed.ents ++ tel.ents) o
      (flattenNeed hed.sure.ned ++ flattenNeed tel.sure.ned) :=
  VwG.splitOf hok G hlax hkeys h1 (fun e he hs => by
    rw [hN e he] at hs
    cases hs)

/-- **The view law of `+into`, the turn of an entry at a soft label given** (`hsoft`: the turn of
`+soft-into`, track V).  The need `rcp` of the edited noun stands first on the side behind. -/
theorem VwG.intoOf {s1 s2 : GenSf TM} {laz don rcp : Lazy LS} {th : Jmp} {o axe : Nat}
    (hok : StOK s1) (G : GoalN s1 laz th) (hlax : laxOK laz = true) (hkeys : KeysOK laz)
    (h1 : intoLS ⟨laz, th⟩ axe s1 = some ((don, rcp, o), s2))
    (hsoft : ∀ e ∈ laz.ents, (HoonMap.get s1.sofp e.o).isSome = true → ∀ sx sy b c, StOK sx →
      sx.soft = s1.soft → sx.g.cond = s1.g.cond → s1.g.bo < sx.g.bo → s1.g.re ≤ sx.g.re →
      HoonMap.get sx.sofp e.o = HoonMap.get s1.sofp e.o →
      softInto e axe sx = some ((b, c), sy) → Turn s1.g.bo sx sy e (b ++ c)) :
    VwG s1 s2 laz.ents th.there (flattenNeed laz.sure.ned) (rcp.ents ++ don.ents) o
      (flattenNeed rcp.sure.ned ++ flattenNeed don.sure.ned) := by
  obtain ⟨rfl, g1, hs, ts, hsure, hspin, eh, et⟩ := intoLS_parts h1 hok
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨bt, hbt, _⟩ := G.th_blk
  have ht : th.there < s1.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s1 th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, G.th_args]) (by simp [finTargets]; exact G.th_soft)
  obtain ⟨lx0, lxe⟩ := laxOK_iff.1 hlax
  have hE : ∀ e ∈ laz.ents, e.o < s1.g.bo := fun e he =>
    EntAt.lt hok (G.ent (entReq e) (List.mem_map.2 ⟨e, he, rfl⟩))
  have hinS : ∀ r ∈ flattenNeed laz.sure.ned, r ∈ lazyRegs laz := fun r hr => mem_lazyRegs.2 (Or.inl hr)
  have hinE : ∀ e ∈ laz.ents, ∀ r ∈ flattenNeed e.sure.ned, r ∈ lazyRegs laz := fun e he r hr =>
    mem_lazyRegs.2 (Or.inr ⟨entReq e, List.mem_map.2 ⟨e, he, rfl⟩, hr⟩)
  obtain ⟨ndS, ndEach, _, _⟩ := goal_partsV G
  have hltS : ∀ x ∈ flattenNeed laz.sure.ned, x < (hopS s1 th).g.re := fun x hx => G.regs x (hinS x hx)
  -- the sure need at the new block
  obtain ⟨_, _, hokA, _, hltA, _, _⟩ := into_step (libS := Formalization.SkaModel.Comp.libRow)
    (gul := A 0) (s := hopS s1 th) hok1 hsure lx0 ndS hltS
    (fun x hx => G.ncond x (hinS x hx)) (hok.sofp_none (Nat.le_refl _)) (hok.soft_none (Nat.le_refl _))
    (fun o' c hc => by
      have h3 := hok.plain_lt (o := o') (c := c) hc
      have h4 := hok.last_lt (o := o') (c := c) hc
      show c.plain ≠ s1.g.bo ∧ c.last ≠ s1.g.bo
      omega)
  obtain ⟨lr, _, _, hn⟩ := intoSure_some hsure
  obtain ⟨_, sibs, C, Mu, I, enr, P0⟩ := intoNeed_specL hn hok1.nodrop ndS hltS
  have P : Prep (at1 s1.g.bo (C ++ Mu)) (hopS s1 th).g g1 := P0
  have V := I.opsV ndS hltS
  rw [← enr] at V
  obtain ⟨Ps, hPs, W⟩ := VwG.gateOf (f := intoEntS axe) hok G hkeys P V hokA (fun r hr => (hltA r hr).1) hspin
    (fun e he sx sy b c kx ksoft kcond kbo kre ksofp hf => by
      cases hp : HoonMap.get s1.sofp e.o with
      | none =>
        have hn : HoonMap.get sx.sofp e.o = none := by rw [ksofp, hp]
        obtain ⟨sh, st, gx, hsp, rfl, rfl, rfl⟩ := intoEntS_plain hf hn
        have hre := G.own.ent (entReq e) (List.mem_map.2 ⟨e, he, rfl⟩)
        exact Turn.intoPlain s1.g.bo kx hsp (lxe e he) (ndEach e he)
          (fun x hx => Nat.lt_of_lt_of_le (G.regs x (hinE e he x hx)) kre)
          (fun x hx => by rw [kcond]; exact G.ncond x (hinE e he x hx)) hn
          (by rw [ksoft]; exact EntAt.soft_none hok (G.ent (entReq e) (List.mem_map.2 ⟨e, he, rfl⟩)))
          (fun o' c hc => by
            rw [ksoft] at hc
            exact ⟨(hre o' c hc).2.1.symm, (hre o' c hc).1.symm⟩)
          (Nat.lt_trans (hE e he) kbo)
      | some p =>
        have hsm : HoonMap.get sx.sofp e.o = some p := by rw [ksofp, hp]
        have hf' : softInto e axe sx = some ((b, c), sy) := by
          unfold intoEntS at hf
          obtain ⟨sof, sz, e1, e2⟩ := bind_some hf
          have e1' : some (HoonMap.get sx.sofp e.o, sx) = some (sof, sz) := e1
          rw [hsm] at e1'
          cases e1'
          exact e2
        exact hsoft e he (by rw [hp]; rfl) sx sy b c kx ksoft kcond kbo kre ksofp hf')
  exact W.congrB
    (fun q => by rw [eh, et, List.mem_append]; exact ((hPs q).trans or_comm).symm)
    (fun r => by rw [List.mem_append, List.mem_append]; exact or_comm)

/-- **The view law of `+into`** (Hoon 6522) for a need with no entry at a soft label: the three view clauses
between the side of the need at `then.nex` and the side of the two needs at the new block, the need of the
edited noun first. -/
theorem VwG.into {s1 s2 : GenSf TM} {laz don rcp : Lazy LS} {th : Jmp} {o axe : Nat}
    (hok : StOK s1) (G : GoalN s1 laz th) (hlax : laxOK laz = true) (hkeys : KeysOK laz)
    (hN : NoSoftEnt s1 laz)
    (h1 : intoLS ⟨laz, th⟩ axe s1 = some ((don, rcp, o), s2)) :
    VwG s1 s2 laz.ents th.there (flattenNeed laz.sure.ned) (rcp.ents ++ don.ents) o
      (flattenNeed rcp.sure.ned ++ flattenNeed don.sure.ned) :=
  VwG.intoOf hok G hlax hkeys h1 (fun e he hs => by
    rw [hN e he] at hs
    cases hs)

/-! ## 5. Two graphs that differ by where a set of registers is filled -/

/-- **Two graphs that differ only by where the registers `R` are filled**: `G` fills them at the end of the
block `h`, `G'` in front of the block `k`.  `h` is `[~ * %hop ~ k]` in both and is the only block that jumps to
`k`.  (The view of an entry at a soft label of the call whose bond block is `k` and whose head is `h`, against
the view of the same entry read as an entry AT `k`.) -/
structure MvG (G G' : BG) (h k : Nat) (R : Nat → Prop) : Prop where
  ne : h ≠ k
  same : ∀ x, x ≠ h → x ≠ k → G' x = G x
  hd : ∃ (par : List Nat) (Y Z Z' : List Pole), G h = some ⟨par, Y ++ Z, Termin.hop (jmp0 k)⟩ ∧
    G' h = some ⟨par, Y ++ Z', Termin.hop (jmp0 k)⟩ ∧ (∀ op ∈ Z, aliasReads op = []) ∧
    (∀ op ∈ Z', aliasReads op = []) ∧ ∀ r, r ∈ Z.filterMap aliasDst ↔ (r ∈ Z'.filterMap aliasDst ∨ R r)
  bd : ∃ (par : List Nat) (W B : List Pole) (fin : Termin), G k = some ⟨par, B, fin⟩ ∧
    G' k = some ⟨par, W ++ B, fin⟩ ∧ (∀ op ∈ W, aliasReads op = []) ∧ ∀ r, r ∈ W.filterMap aliasDst ↔ R r
  pred : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there = k → x = h

/-- A read of a block `[par (Y ++ Z) %hop ~ k]` whose end `Z` reads nothing is a read of `Y`, so it is a read
of the block with any other end. -/
theorem read_headV {par : List Nat} {Y Z Z' : List Pole} {k i r : Nat} (hZ : ∀ op ∈ Z, aliasReads op = [])
    (hrd : ReadAt ⟨par, Y ++ Z, Termin.hop (jmp0 k)⟩ i r)
    (hn : r ∉ ((Y ++ Z).take i).filterMap aliasDst) :
    ReadAt ⟨par, Y ++ Z', Termin.hop (jmp0 k)⟩ i r ∧ r ∉ ((Y ++ Z').take i).filterMap aliasDst := by
  have hi : i < Y.length := by
    rcases Nat.lt_or_ge i Y.length with hi | hi
    · exact hi
    · exfalso
      rw [readAt_iff] at hrd
      rcases hrd with ⟨op, hop, hro⟩ | ⟨e, hro⟩
      · have hop' : (Y ++ Z)[i]? = some op := hop
        rw [List.getElem?_append_right hi] at hop'
        rw [hZ op (List.mem_of_getElem? hop')] at hro; cases hro
      · have hro' : r ∈ finRegs (Termin.hop (jmp0 k)) := hro
        simp [finRegs, Formalization.SkaModel.Opt.jmpRegs, jmp0] at hro'
  constructor
  · rw [readAt_iff] at hrd ⊢
    rcases hrd with ⟨op, hop, hro⟩ | ⟨e, _⟩
    · refine Or.inl ⟨op, ?_, hro⟩
      have hop' : (Y ++ Z)[i]? = some op := hop
      show (Y ++ Z')[i]? = some op
      rw [List.getElem?_append_left hi] at hop' ⊢
      exact hop'
    · have e' : i = (Y ++ Z).length := e
      rw [List.length_append] at e'; omega
  · intro hin
    apply hn
    obtain ⟨j, op, hji, hop, hd⟩ := mem_dst_take.1 hin
    have hj : j < Y.length := by omega
    rw [List.getElem?_append_left hj] at hop
    exact mem_dst_take.2 ⟨j, op, hji, by rw [List.getElem?_append_left hj]; exact hop, hd⟩

/-- A block that reaches another is that block, or reaches a block that jumps to it. -/
theorem gFrom_lastV {G : BG} {x z : Nat} (hg : GFrom G x z) :
    x = z ∨ ∃ y b j, GFrom G x y ∧ G y = some b ∧ j ∈ getJmps b.fin ∧ j.there = z := by
  induction hg with
  | refl x => exact Or.inl rfl
  | @step x z b j hb hj hg' ih =>
    right
    rcases ih with e | ⟨y, b', j', h1, h2, h3, h4⟩
    · exact ⟨x, b, j, GFrom.refl x, hb, hj, e⟩
    · exact ⟨y, b', j', GFrom.step hb hj h1, h2, h3, h4⟩

theorem MvG.blkB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x : Nat} {b' : Blob}
    (hb : G' x = some b') : ∃ b, G x = some b ∧ b.fin = b'.fin := by
  obtain ⟨par, Y, Z, Z', g1, g2, _⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, _⟩ := M.bd
  by_cases hx : x = h
  · rw [hx] at hb ⊢; rw [g2] at hb; cases hb; exact ⟨_, g1, rfl⟩
  · by_cases hk : x = k
    · rw [hk] at hb ⊢; rw [g4] at hb; cases hb; exact ⟨_, g3, rfl⟩
    · exact ⟨b', by rw [← M.same x hx hk]; exact hb, rfl⟩

theorem MvG.blkF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x : Nat} {b : Blob}
    (hb : G x = some b) : ∃ b', G' x = some b' ∧ b'.fin = b.fin := by
  obtain ⟨par, Y, Z, Z', g1, g2, _⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, _⟩ := M.bd
  by_cases hx : x = h
  · rw [hx] at hb ⊢; rw [g1] at hb; cases hb; exact ⟨_, g2, rfl⟩
  · by_cases hk : x = k
    · rw [hk] at hb ⊢; rw [g3] at hb; cases hb; exact ⟨_, g4, rfl⟩
    · exact ⟨b, by rw [M.same x hx hk]; exact hb, rfl⟩

/-- Reach is the same in both graphs. -/
theorem MvG.reachB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x z : Nat}
    (hg : GFrom G' x z) : GFrom G x z :=
  gFrom_congr (fun y b' hb' => by
    obtain ⟨b, h1, h2⟩ := M.blkB hb'
    exact ⟨b, h1, fun j hj => ⟨j, by rw [h2]; exact hj, rfl⟩⟩) hg

theorem MvG.reachF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x z : Nat}
    (hg : GFrom G x z) : GFrom G' x z :=
  gFrom_congr (fun y b hb => by
    obtain ⟨b', h1, h2⟩ := M.blkF hb
    exact ⟨b', h1, fun j hj => ⟨j, by rw [h2]; exact hj, rfl⟩⟩) hg

/-- The head reaches the block of the bond. -/
theorem MvG.hopK {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) : GFrom G h k := by
  obtain ⟨par, Y, Z, Z', g1, _⟩ := M.hd
  exact GFrom.step g1 (j := jmp0 k) (by simp [getJmps]) (GFrom.refl k)

/-- A register filled in front of `k` is not live at `k`. -/
theorem MvG.noLiveK {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {r : Nat} (hr : R r) :
    ¬ Live G' k r := by
  obtain ⟨par, W, B, fin, g3, g4, hW, hWR⟩ := M.bd
  intro hl
  have hd : r ∈ W.filterMap aliasDst := (hWR r).2 hr
  rcases Live.inv hl g4 with ⟨i, hrd, hp, hn⟩ | ⟨j, hj, _, hn⟩
  · exact hn (read_fills hW hrd hd)
  · apply hn
    show r ∈ par ++ (W ++ B).filterMap aliasDst
    rw [List.filterMap_append]
    exact List.mem_append_right _ (List.mem_append_left _ hd)

set_option maxHeartbeats 800000 in
/-- **What is live with the fills in front of `k` is live with them at the end of `h`.** -/
theorem MvG.liveB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x r : Nat}
    (hl : Live G' x r) : Live G x r := by
  obtain ⟨par, Y, Z, Z', g1, g2, hZ, hZ', hZR⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, hW, hWR⟩ := M.bd
  induction hl with
  | @read x b' i r hb hrd hp hn =>
    by_cases hx : x = h
    · rw [hx] at hb ⊢; rw [g2] at hb; cases hb
      obtain ⟨a1, a2⟩ := read_headV (Z' := Z) hZ' hrd hn
      exact Live.read g1 a1 hp a2
    · by_cases hk : x = k
      · rw [hk] at hb ⊢; rw [g4] at hb; cases hb
        rcases readAt_pref hrd with ⟨op, hop, hro⟩ | ⟨hle, hall⟩
        · rw [hW op (List.mem_of_getElem? hop)] at hro; cases hro
        · have h0 : ReadAt ⟨par2, B, fin⟩ (i - W.length) r := hall []
          refine Live.read g3 h0 hp ?_
          intro hin
          apply hn
          obtain ⟨j, op, hji, hop, hd⟩ := mem_dst_take.1 hin
          exact mem_dst_take.2 ⟨j + W.length, op, by omega,
            by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hop, hd⟩
      · rw [M.same x hx hk] at hb
        exact Live.read hb hrd hp hn
  | @edge x b' j r hb hj hl' hn ih =>
    by_cases hx : x = h
    · rw [hx] at hb ⊢; rw [g2] at hb; cases hb
      refine Live.edge g1 hj ih ?_
      intro hin
      have hin' : r ∈ par ++ (Y ++ Z).filterMap aliasDst := hin
      rw [List.filterMap_append] at hin'
      have hn' : r ∉ par ++ (Y.filterMap aliasDst ++ Z'.filterMap aliasDst) := by
        intro h0; apply hn
        show r ∈ par ++ (Y ++ Z').filterMap aliasDst
        rw [List.filterMap_append]; exact h0
      rcases List.mem_append.1 hin' with h1 | h1
      · exact hn' (List.mem_append_left _ h1)
      · rcases List.mem_append.1 h1 with h2 | h2
        · exact hn' (List.mem_append_right _ (List.mem_append_left _ h2))
        · rcases (hZR r).1 h2 with h3 | h3
          · exact hn' (List.mem_append_right _ (List.mem_append_right _ h3))
          · have ej : j = jmp0 k := by simpa [getJmps] using hj
            rw [ej] at hl'
            exact M.noLiveK h3 hl'
    · by_cases hk : x = k
      · rw [hk] at hb ⊢; rw [g4] at hb; cases hb
        refine Live.edge g3 hj ih ?_
        intro hin
        apply hn
        have hin' : r ∈ par2 ++ B.filterMap aliasDst := hin
        show r ∈ par2 ++ (W ++ B).filterMap aliasDst
        rw [List.filterMap_append]
        rcases List.mem_append.1 hin' with h1 | h1
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_append_right _ h1)
      · rw [M.same x hx hk] at hb
        exact Live.edge hb hj ih hn

set_option maxHeartbeats 800000 in
/-- **What is live with the fills at the end of `h` is live with them in front of `k`**, at every block but
`k`, and at `k` for a register that is not filled. -/
theorem MvG.liveF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x r : Nat}
    (hl : Live G x r) : (x = k → ¬ R r) → Live G' x r := by
  obtain ⟨par, Y, Z, Z', g1, g2, hZ, hZ', hZR⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, hW, hWR⟩ := M.bd
  induction hl with
  | @read x b i r hb hrd hp hn =>
    intro hxk
    by_cases hx : x = h
    · rw [hx] at hb ⊢; rw [g1] at hb; cases hb
      obtain ⟨a1, a2⟩ := read_headV (Z' := Z') hZ hrd hn
      exact Live.read g2 a1 hp a2
    · by_cases hk : x = k
      · rw [hk] at hb ⊢; rw [g3] at hb; cases hb
        have hrd0 : ReadAt ⟨par2, [] ++ B, fin⟩ i r := hrd
        rcases readAt_pref hrd0 with ⟨op, hop, _⟩ | ⟨_, hall⟩
        · simp at hop
        · have h1 : ReadAt ⟨par2, W ++ B, fin⟩ (i + W.length) r := hall W
          refine Live.read g4 h1 hp ?_
          intro hin
          obtain ⟨j, op, hji, hop, hd⟩ := mem_dst_take.1 hin
          by_cases hjw : j < W.length
          · rw [List.getElem?_append_left hjw] at hop
            exact hxk hk ((hWR r).1 (mem_dst.2 ⟨j, op, hop, hd⟩))
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hjw)] at hop
            exact hn (mem_dst_take.2 ⟨j - W.length, op, by omega, hop, hd⟩)
      · rw [← M.same x hx hk] at hb
        exact Live.read hb hrd hp hn
  | @edge x b j r hb hj hl' hn ih =>
    intro hxk
    by_cases hx : x = h
    · rw [hx] at hb ⊢; rw [g1] at hb; cases hb
      have hn' : r ∉ par ++ (Y.filterMap aliasDst ++ Z.filterMap aliasDst) := by
        intro h0; apply hn
        show r ∈ par ++ (Y ++ Z).filterMap aliasDst
        rw [List.filterMap_append]; exact h0
      have hnZ : ¬ R r := fun hr =>
        hn' (List.mem_append_right _ (List.mem_append_right _ ((hZR r).2 (Or.inr hr))))
      refine Live.edge g2 hj (ih (fun _ => hnZ)) ?_
      intro hin
      have hin' : r ∈ par ++ (Y ++ Z').filterMap aliasDst := hin
      rw [List.filterMap_append] at hin'
      rcases List.mem_append.1 hin' with h1 | h1
      · exact hn' (List.mem_append_left _ h1)
      · rcases List.mem_append.1 h1 with h2 | h2
        · exact hn' (List.mem_append_right _ (List.mem_append_left _ h2))
        · exact hn' (List.mem_append_right _ (List.mem_append_right _ ((hZR r).2 (Or.inl h2))))
    · have hjk : j.there = k → ¬ R r := fun e => absurd (M.pred x b j hb hj e) hx
      by_cases hk : x = k
      · rw [hk] at hb ⊢; rw [g3] at hb; cases hb
        refine Live.edge g4 hj (ih hjk) ?_
        intro hin
        have hin' : r ∈ par2 ++ (W ++ B).filterMap aliasDst := hin
        rw [List.filterMap_append] at hin'
        rcases List.mem_append.1 hin' with h1 | h1
        · exact hn (List.mem_append_left _ h1)
        · rcases List.mem_append.1 h1 with h2 | h2
          · exact hxk hk ((hWR r).1 h2)
          · exact hn (List.mem_append_right _ h2)
      · rw [← M.same x hx hk] at hb
        exact Live.edge hb hj (ih hjk) hn

set_option maxHeartbeats 800000 in
/-- **A definition at or below a block, with the fills in front of `k`**: it is one with the fills at the end
of `h`, or the block is `k` and the register is filled. -/
theorem MvG.defB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x r : Nat}
    (hd : DefB G' x r) : DefB G x r ∨ (x = k ∧ R r) := by
  obtain ⟨par, Y, Z, Z', g1, g2, hZ, hZ', hZR⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, hW, hWR⟩ := M.bd
  obtain ⟨z, bz, hg, hz, hr⟩ := hd
  have hg0 := M.reachB hg
  by_cases hzh : z = h
  · left
    rw [hzh] at hz hg0; rw [g2] at hz; cases hz
    refine ⟨h, _, hg0, g1, ?_⟩
    have hr' : r ∈ par ++ (Y ++ Z').filterMap aliasDst := hr
    show r ∈ par ++ (Y ++ Z).filterMap aliasDst
    rw [List.filterMap_append] at hr' ⊢
    rcases List.mem_append.1 hr' with h1 | h1
    · exact List.mem_append_left _ h1
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact List.mem_append_right _ (List.mem_append_left _ h2)
      · exact List.mem_append_right _ (List.mem_append_right _ ((hZR r).2 (Or.inl h2)))
  · by_cases hzk : z = k
    · rw [hzk] at hz hg0; rw [g4] at hz; cases hz
      have hr' : r ∈ par2 ++ (W ++ B).filterMap aliasDst := hr
      rw [List.filterMap_append] at hr'
      have old : r ∈ par2 ++ B.filterMap aliasDst → DefB G x r := fun h1 => ⟨k, _, hg0, g3, h1⟩
      rcases List.mem_append.1 hr' with h1 | h1
      · exact Or.inl (old (List.mem_append_left _ h1))
      · rcases List.mem_append.1 h1 with h2 | h2
        · have hR := (hWR r).1 h2
          rcases gFrom_lastV hg0 with e | ⟨y, b, j, y1, y2, y3, y4⟩
          · exact Or.inr ⟨e, hR⟩
          · have ey := M.pred y b j y2 y3 y4
            rw [ey] at y1
            left
            refine ⟨h, _, y1, g1, ?_⟩
            show r ∈ par ++ (Y ++ Z).filterMap aliasDst
            rw [List.filterMap_append]
            exact List.mem_append_right _ (List.mem_append_right _ ((hZR r).2 (Or.inr hR)))
        · exact Or.inl (old (List.mem_append_right _ h2))
    · left
      exact ⟨z, bz, hg0, by rw [← M.same z hzh hzk]; exact hz, hr⟩

set_option maxHeartbeats 800000 in
/-- A definition at or below a block, with the fills at the end of `h`, is one with the fills in front of `k`. -/
theorem MvG.defF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {x r : Nat}
    (hd : DefB G x r) : DefB G' x r := by
  obtain ⟨par, Y, Z, Z', g1, g2, hZ, hZ', hZR⟩ := M.hd
  obtain ⟨par2, W, B, fin, g3, g4, hW, hWR⟩ := M.bd
  obtain ⟨z, bz, hg, hz, hr⟩ := hd
  have hg0 := M.reachF hg
  by_cases hzh : z = h
  · rw [hzh] at hz hg0; rw [g1] at hz; cases hz
    have hr' : r ∈ par ++ (Y ++ Z).filterMap aliasDst := hr
    rw [List.filterMap_append] at hr'
    have old : r ∈ par ++ (Y.filterMap aliasDst ++ Z'.filterMap aliasDst) → DefB G' x r := fun h1 =>
      ⟨h, _, hg0, g2, by
        show r ∈ par ++ (Y ++ Z').filterMap aliasDst
        rw [List.filterMap_append]; exact h1⟩
    rcases List.mem_append.1 hr' with h1 | h1
    · exact old (List.mem_append_left _ h1)
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact old (List.mem_append_right _ (List.mem_append_left _ h2))
      · rcases (hZR r).1 h2 with h3 | h3
        · exact old (List.mem_append_right _ (List.mem_append_right _ h3))
        · refine ⟨k, _, hg0.trans (M.reachF M.hopK), g4, ?_⟩
          show r ∈ par2 ++ (W ++ B).filterMap aliasDst
          rw [List.filterMap_append]
          exact List.mem_append_right _ (List.mem_append_left _ ((hWR r).2 h3))
  · by_cases hzk : z = k
    · rw [hzk] at hz hg0; rw [g3] at hz; cases hz
      refine ⟨k, _, hg0, g4, ?_⟩
      have hr' : r ∈ par2 ++ B.filterMap aliasDst := hr
      show r ∈ par2 ++ (W ++ B).filterMap aliasDst
      rw [List.filterMap_append]
      rcases List.mem_append.1 hr' with h1 | h1
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_right _ h1)
    · exact ⟨z, bz, hg0, by rw [M.same z hzh hzk]; exact hz, hr⟩

/-- **(ARG-ND) with the fills in front of `k`**, from (ARG-ND) with them at the end of `h`: the only jump to `k`
is the hop of `h`, which passes nothing. -/
theorem MvG.argF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) (hND : ArgND G) :
    ArgND G' := by
  intro y b' j hb' hj r hr hd
  obtain ⟨b, hb, hf⟩ := M.blkB hb'
  rw [← hf] at hj
  rcases M.defB hd with h1 | ⟨h1, _⟩
  · exact hND y b j hb hj r hr h1
  · have ey := M.pred y b j hb hj h1
    obtain ⟨par, Y, Z, Z', g1, _⟩ := M.hd
    rw [ey] at hb; rw [g1] at hb; cases hb
    have ej : j = jmp0 k := by simpa [getJmps] using hj
    rw [ej] at hr
    simp [jmp0] at hr

theorem MvG.argB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) (hND : ArgND G') :
    ArgND G := by
  intro y b j hb hj r hr hd
  obtain ⟨b', hb', hf⟩ := M.blkF hb
  exact hND y b' j hb' (by rw [hf]; exact hj) r hr (M.defF hd)

/-- (ARG-NS) is the same in both graphs. -/
theorem MvG.nsF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {t : Nat} {X : List Nat}
    (hNS : ArgNS G t X) : ArgNS G' t X := by
  intro y b' j hb' hj r hr hg
  obtain ⟨b, hb, hf⟩ := M.blkB hb'
  exact hNS y b j hb (by rw [hf]; exact hj) r hr (M.reachB hg)

theorem MvG.nsB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {t : Nat} {X : List Nat}
    (hNS : ArgNS G' t X) : ArgNS G t X := by
  intro y b j hb hj r hr hg
  obtain ⟨b', hb', hf⟩ := M.blkF hb
  exact hNS y b' j hb' (by rw [hf]; exact hj) r hr (M.reachF hg)

/-- **(SRC-ND) with the fills in front of `k`**, from (SRC-ND) with them at the end of `h`, when no record of
the call at `k` has a filled register as its source. -/
theorem MvG.srcF {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {s : GenSf TM}
    (h0 : SrcNDv G s)
    (hR : ∀ c, HoonMap.get s.soft k = some c → ∀ q ∈ c.req, ¬ R (unproxy s.g.cond q.1)) : SrcNDv G' s := by
  intro o c hc q hq hd
  rcases M.defB hd with h1 | ⟨h1, h2⟩
  · exact h0 o c hc q hq h1
  · rw [h1] at hc; exact hR c hc q hq h2

theorem MvG.srcB {G G' : BG} {h k : Nat} {R : Nat → Prop} (M : MvG G G' h k R) {s : GenSf TM}
    (h0 : SrcNDv G' s) : SrcNDv G s := fun o c hc q hq hd => h0 o c hc q hq (M.defF hd)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.RunSpec.SplitL.opsV
#print axioms Formalization.SkaModel.RunSpec.IntoL.opsV
#print axioms Formalization.SkaModel.Total.OpsV.frontSure
#print axioms Formalization.SkaModel.Total.OpsV.frontEnt
#print axioms Formalization.SkaModel.Total.Turns.vw
#print axioms Formalization.SkaModel.Total.spin_turns
#print axioms Formalization.SkaModel.Total.Turn.splitPlain
#print axioms Formalization.SkaModel.Total.Turn.intoPlain
#print axioms Formalization.SkaModel.Total.VwG.sureOps
#print axioms Formalization.SkaModel.Total.VwG.gateOf
#print axioms Formalization.SkaModel.Total.VwG.splitOf
#print axioms Formalization.SkaModel.Total.VwG.split
#print axioms Formalization.SkaModel.Total.VwG.intoOf
#print axioms Formalization.SkaModel.Total.VwG.into
#print axioms Formalization.SkaModel.Total.MvG.liveB
#print axioms Formalization.SkaModel.Total.MvG.liveF
#print axioms Formalization.SkaModel.Total.MvG.defB
#print axioms Formalization.SkaModel.Total.MvG.defF
#print axioms Formalization.SkaModel.Total.MvG.argF
#print axioms Formalization.SkaModel.Total.MvG.argB
#print axioms Formalization.SkaModel.Total.MvG.nsF
#print axioms Formalization.SkaModel.Total.MvG.nsB
#print axioms Formalization.SkaModel.Total.MvG.srcF
#print axioms Formalization.SkaModel.Total.MvG.srcB
