import lemmas.RunS.RunVwGate

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The second consumer: fronts at blocks that hold entries behind (track VC, run one, 2026-12-23)

`VwG.ofFront` (`RunVwGate.lean`) is the consumer of a gate that hands back NO entry and whose fronts read the
registers handed back only.  `+copy` (Hoon `+copy` 6399, `+copy-lazy` 6407, `+copy-need-make-ops` 6660) is not of
that shape: at every block that holds an entry of both needs it puts moves in FRONT of the block which read the
registers of the MERGED entry (an entry handed back, which the view fills in front of the front) and define the
registers of the two entries; entries at a block of one need only are kept.

`FrontE Ea Eb o ga gb s s'`: the step from `s` to `s'` makes no block, changes no record, no soft label and no
proxy, and puts a front at blocks; it meets the side `(Ea, o, ga)` and hands back `(Eb, o, gb)`.  Per block `x`:

* **(READ)**: an op of the front of `x`, read through the proxies, reads a register of `gb`, or the destination
  of an op in front of it in the same front, or a register of an entry of `Eb` AT `x`.
* **(COVER)**: at `o`, a register of `ga` is of `gb` or defined by the front; a register of an entry of `Ea` at
  `x` is a register of an entry of `Eb` at `x` (kept) or defined by the front of `x`.
* **(DEFS-AT)**: a destination of the front of `x` is a new register, or (at `o`) a register of `ga`, or a
  register of an entry of `Ea` at `x`; it is no proxy.  (That it is no register handed back is not asked: no
  clause needs it.)
* **(ENT-AT)**: a register of an entry of `Eb` at `x` is new, or (at `o`) of `ga`, or a register of an entry of
  `Ea` at `x`.  ("New or of some entry of `Ea`" is not enough, by a hand-built value: `Ea = [⟨x2, this b⟩]`,
  `Eb = [⟨x2, this b⟩, ⟨x1, this b⟩]`, no front, a block that passes `b` to `x1`, `x1` not reaching `x2`:
  (ARG-ND) holds before and fails behind.)

Beside them: the entries at soft labels are the same on both sides (`softE`), and a register of `gb` is new or
of `ga` (`sure`; "or of an entry of `Ea`" is not enough: `Ea = Eb = [⟨x2, this b⟩]`, `ga = []`, `gb = [b]`, a
block that passes `b` to `o`, `o` not reaching `x2`: (ARG-NS) at `o` fails behind).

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

/-! ## 1. The statement of the step -/

/-- `ρ` is a register of an entry of `E` at the label `x`. -/
def EntsAt (E : List (LazyEnt LS)) (x ρ : Nat) : Prop := ∃ e ∈ E, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned

/-- **A step that puts fronts at blocks which hold entries behind** (the shape of `+copy-lazy`): see the text at
the top of the file. -/
structure FrontE (Ea Eb : List (LazyEnt LS)) (o : Nat) (ga gb : List Nat) (s s' : GenSf TM) : Prop where
  soft : s'.soft = s.soft
  sofp : s'.sofp = s.sofp
  cond : s'.g.cond = s.g.cond
  /-- no new block -/
  new : ∀ x, HoonMap.get s.g.blocks x = none → HoonMap.get s'.g.blocks x = none
  /-- a block keeps its parameters and its end and gets a front: (READ), (COVER) at `o` and at the entries,
  (DEFS-AT), (ENT-AT) -/
  blk : ∀ x b, HoonMap.get s.g.blocks x = some b → ∃ K,
    HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ ∧
    RdOps (fun ρ => ρ ∈ gb ∨ EntsAt Eb x ρ) (K.map (renPole (unproxy s.g.cond))) ∧
    (x = o → ∀ ρ ∈ ga, ρ ∈ gb ∨ ρ ∈ K.filterMap aliasDst) ∧
    (∀ ρ, EntsAt Ea x ρ → EntsAt Eb x ρ ∨ ρ ∈ K.filterMap aliasDst) ∧
    (∀ d ∈ K.filterMap aliasDst, (s.g.re ≤ d ∨ (x = o ∧ d ∈ ga) ∨ EntsAt Ea x d) ∧
      unproxy s.g.cond d = d) ∧
    (∀ ρ, EntsAt Eb x ρ → s.g.re ≤ ρ ∨ (x = o ∧ ρ ∈ ga) ∨ EntsAt Ea x ρ)
  /-- the entries at soft labels are kept, both ways -/
  softE : ∀ e : LazyEnt LS, (HoonMap.get s.sofp e.o).isSome = true → (e ∈ Eb ↔ e ∈ Ea)
  /-- a sure register handed back is new or a sure register of the side before -/
  sure : ∀ r ∈ gb, s.g.re ≤ r ∨ r ∈ ga

/-- The soft homes are those of the state before. -/
theorem FrontE.home {Ea Eb : List (LazyEnt LS)} {o : Nat} {ga gb : List Nat} {s s' : GenSf TM}
    (hF : FrontE Ea Eb o ga gb s s') (l : Nat) : softHome s' l = softHome s l := by
  unfold softHome; rw [hF.sofp, hF.soft]

/-- An entry with a soft home is at a soft label. -/
theorem softHome_isSome {s : GenSf TM} {l k : Nat} (h : softHome s l = some k) :
    (HoonMap.get s.sofp l).isSome = true := by
  cases hp : HoonMap.get s.sofp l with
  | none => simp [softHome, hp] at h
  | some p => rfl

/-! ## 2. A read behind the fills in front -/

/-- A register that the fills in front define is defined in front of every read of the block. -/
theorem read_fills {par : List Nat} {P' R : List Pole} {fin : Termin} {i r : Nat}
    (hP' : ∀ op ∈ P', aliasReads op = []) (h : ReadAt ⟨par, P' ++ R, fin⟩ i r)
    (hr : r ∈ P'.filterMap aliasDst) : r ∈ ((P' ++ R).take i).filterMap aliasDst := by
  have hle : P'.length ≤ i := by
    rcases Nat.lt_or_ge i P'.length with hi | hi
    · exfalso
      rw [readAt_iff] at h
      rcases h with ⟨op, hop, hro⟩ | ⟨e, _⟩
      · have hop' : (P' ++ R)[i]? = some op := hop
        rw [List.getElem?_append_left hi] at hop'
        rw [hP' op (List.mem_of_getElem? hop')] at hro; cases hro
      · have e' : i = (P' ++ R).length := e
        rw [List.length_append] at e'; omega
    · exact hi
  obtain ⟨m, op, hm, hd⟩ := mem_dst.1 hr
  exact mem_dst_take.2 ⟨m, op, by have := getElem?_lt hm; omega, getElem?_appL hm, hd⟩

/-! ## 3. (LIVE-REL) -/

set_option maxHeartbeats 1600000 in
/-- **(LIVE-REL) of a step that puts fronts at blocks with entries behind**: what is live behind at `o` is of
`gb`, or was live before and is not of `ga`.  `hnl`: a block is no soft label. -/
theorem LiveRel.ofFront2 {s s' : GenSf TM} {Ea Eb F : List (LazyEnt LS)} {o : Nat} {ga gb : List Nat}
    (hF : FrontE Ea Eb o ga gb s s')
    (hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none) :
    LiveRel (viewE (Ea ++ F) s) (viewE (Eb ++ F) s') [o] ga [o] gb := by
  classical
  have hsh := hF.home
  -- the two blocks at a label
  have blkD : ∀ k, k ≠ 0 → ∀ b, HoonMap.get s.g.blocks k = some b →
      ∃ (K P P' M C Qb Qa : List Pole) (par : List Nat) (fin : Termin),
        viewE (Ea ++ F) s k = some ⟨par, P ++ M ++ C ++ Qb, fin⟩ ∧
        viewE (Eb ++ F) s' k = some ⟨par, P' ++ K ++ M ++ C ++ Qa, fin⟩ ∧
        (∀ op ∈ P', aliasReads op = []) ∧ (∀ op ∈ Qa, aliasReads op = []) ∧
        (∀ op ∈ C, aliasDst op = none) ∧
        RdOps (fun ρ => ρ ∈ gb ∨ ρ ∈ P'.filterMap aliasDst) K ∧
        (∀ r ∈ P.filterMap aliasDst, r ∈ P'.filterMap aliasDst ∨ r ∈ K.filterMap aliasDst) ∧
        (∀ r ∈ Qb.filterMap aliasDst, r ∈ Qa.filterMap aliasDst) ∧
        (k = o → ∀ r ∈ ga, r ∈ gb ∨ r ∈ K.filterMap aliasDst) := by
    intro k hk b hb
    obtain ⟨K, hb', hrd, hcg, hce, hda, hea⟩ := hF.blk k b hb
    have hk0 : softHome s k = none := by simp [softHome, hnl k b hb]
    refine ⟨K.map (renPole (unproxy s.g.cond)), fillOps (entOwnL (Ea ++ F) s k),
      fillOps (entOwnL (Eb ++ F) s' k),
      b.body.map (renPole (unproxy s.g.cond)), (vwCels s.soft k).map (renPole (unproxy s.g.cond)),
      (vwFills s.soft k).map (renPole (unproxy s.g.cond)) ++ fillOps (entSoftL (Ea ++ F) s k),
      (vwFills s.soft k).map (renPole (unproxy s.g.cond)) ++ fillOps (entSoftL (Eb ++ F) s' k),
      b.par.map (unproxy s.g.cond), renFin (unproxy s.g.cond) b.fin, ?_, ?_, fun op h => fillOps_reads h,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [viewE_ne _ _ hk, hb, reqOps_eq]
      simp only [Option.map_some, List.map_append, List.append_assoc]
    · rw [viewE_ne _ _ hk, hb', reqOps_eq, hF.cond, hF.soft]
      simp only [Option.map_some, List.map_append, List.append_assoc]
    · -- the end behind reads nothing
      intro op hop
      rcases List.mem_append.1 hop with h | h
      · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 h
        obtain ⟨c, e, y, x, _, _, _, _, rfl⟩ := mem_vwFills.1 hp0
        exact reads_immV _ _ _
      · exact fillOps_reads h
    · -- the guards define nothing
      intro op hop
      obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hop
      obtain ⟨c, e, y, _, _, _, rfl⟩ := mem_vwCels.1 hp0
      rfl
    · -- (READ): a register of an entry handed back at `k` is filled in front
      intro i op ρ hi hρ
      rcases hrd i op ρ hi hρ with (h | ⟨e, he, heo, hx⟩) | h
      · exact Or.inl (Or.inl h)
      · refine Or.inl (Or.inr ?_)
        rw [fillOps_dst]
        exact mem_entOwnL.2 ⟨e, List.mem_append_left _ he, by rw [hsh, heo]; exact hk0, heo, hx⟩
      · exact Or.inr h
    · -- the fills in front before
      intro r hr
      rw [fillOps_dst] at hr
      obtain ⟨e, he, hh, hko, hx⟩ := mem_entOwnL.1 hr
      rcases List.mem_append.1 he with he | he
      · rcases hce r ⟨e, he, hko, hx⟩ with ⟨e', he', hko', hx'⟩ | h
        · left
          rw [fillOps_dst]
          exact mem_entOwnL.2 ⟨e', List.mem_append_left _ he', by rw [hsh, hko']; exact hk0, hko', hx'⟩
        · exact Or.inr (dst_map h (hda r h).2)
      · left
        rw [fillOps_dst]
        exact mem_entOwnL.2 ⟨e, List.mem_append_right _ he, by rw [hsh]; exact hh, hko, hx⟩
    · -- the end before
      intro r hr
      rw [List.filterMap_append] at hr ⊢
      rcases List.mem_append.1 hr with h | h
      · exact List.mem_append_left _ h
      · refine List.mem_append_right _ ?_
        rw [fillOps_dst] at h ⊢
        obtain ⟨e, he, hh, hx⟩ := mem_entSoftL.1 h
        rcases List.mem_append.1 he with he | he
        · exact mem_entSoftL.2 ⟨e, List.mem_append_left _ ((hF.softE e (softHome_isSome hh)).2 he),
            by rw [hsh]; exact hh, hx⟩
        · exact mem_entSoftL.2 ⟨e, List.mem_append_right _ he, by rw [hsh]; exact hh, hx⟩
    · -- (COVER) of the registers `ga` at `o`
      intro hko r hr
      rcases hcg hko r hr with h | h
      · exact Or.inl h
      · exact Or.inr (dst_map h (hda r h).2)
  -- the hypotheses of `Live.growN`
  have key : ∀ k b', viewE (Eb ++ F) s' k = some b' → ∃ b, viewE (Ea ++ F) s k = some b ∧
      (∀ j ∈ getJmps b'.fin, ∃ j0 ∈ getJmps b.fin, j0.there = j.there) ∧
      (∀ r ∈ blockDefs b, r ∈ blockDefs b' ∨ r ∈ gb ∨ ¬ Live (viewE (Eb ++ F) s') k r) ∧
      ∀ i r, ReadAt b' i r → r ∈ gb ∨ r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst ∨
        ∃ i0, ReadAt b i0 r ∧ (r ∈ b.par → r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst) ∧
          (r ∈ (b.body.take i0).filterMap aliasDst → r ∈ b'.par ∨ r ∈ (b'.body.take i).filterMap aliasDst) := by
    intro k b' hb'
    by_cases hk : k = 0
    · rw [hk, viewE_zero] at hb'; cases hb'
    · cases hraw : HoonMap.get s.g.blocks k with
      | none => rw [viewE_ne _ _ hk, hF.new k hraw] at hb'; cases hb'
      | some b =>
        obtain ⟨K, P, P', M, C, Qb, Qa, par, fin, v1, v2, a1, a2, a3, a4, a5, a6, _⟩ := blkD k hk b hraw
        rw [v2] at hb'
        cases hb'
        obtain ⟨hd, hrd⟩ := blk_gate (fun ρ => ρ ∈ gb ∨ ρ ∈ P'.filterMap aliasDst) (par := par) (P := P)
          (M := M) (Cb := C) (Ca := C) (Qb := Qb) (fin := fin) a1 a2 a3 a4
          (fun r hr => Or.inr (a5 r hr)) (fun op hop r hr => Or.inr (Or.inr ⟨op, hop, hr⟩))
          (fun r hr => Or.inr (Or.inr (Or.inr (a6 r hr))))
        have e : P' ++ K ++ M ++ C ++ Qa = P' ++ (K ++ M ++ C ++ Qa) := by simp only [List.append_assoc]
        refine ⟨_, v1, fun j hj => ⟨j, hj, rfl⟩, fun r hr => ?_, fun i r hr => ?_⟩
        · rcases hd r hr with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · left
            show r ∈ par ++ (P' ++ K ++ M ++ C ++ Qa).filterMap aliasDst
            refine List.mem_append_right _ ?_
            simp only [List.filterMap_append, List.mem_append]
            exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · rcases hrd i r hr with (h | h) | h | ⟨i0, h1, h2⟩
          · exact Or.inl h
          · have hr' : ReadAt ⟨par, P' ++ (K ++ M ++ C ++ Qa), fin⟩ i r := by rw [← e]; exact hr
            have h3 := read_fills a1 hr' h
            rw [← e] at h3
            exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr ⟨i0, h1, fun hp => Or.inl hp, fun hx => Or.inr (h2 hx)⟩))
  intro h' hh' r hr
  have eo : h' = o := by simpa using hh'
  subst eo
  by_cases hg : r ∈ ga
  · by_cases hs : r ∈ gb
    · exact Or.inl hs
    · exfalso
      obtain ⟨b', hb'⟩ : ∃ b', viewE (Eb ++ F) s' h' = some b' := by
        cases hr with
        | read hb _ _ _ => exact ⟨_, hb⟩
        | edge hb _ _ _ => exact ⟨_, hb⟩
      have hk : h' ≠ 0 := fun h0 => by rw [h0, viewE_zero] at hb'; cases hb'
      cases hraw : HoonMap.get s.g.blocks h' with
      | none => rw [viewE_ne _ _ hk, hF.new h' hraw] at hb'; cases hb'
      | some b =>
        obtain ⟨K, P, P', M, C, Qb, Qa, par, fin, v1, v2, a1, a2, a3, a4, a5, a6, a7⟩ := blkD h' hk b hraw
        have hK : r ∈ K.filterMap aliasDst := (a7 rfl r hg).resolve_left hs
        have e : P' ++ K ++ M ++ C ++ Qa = P' ++ K ++ (M ++ C ++ Qa) := by simp only [List.append_assoc]
        have e2 : P' ++ K ++ (M ++ C ++ Qa) = P' ++ (K ++ (M ++ C ++ Qa)) := by simp only [List.append_assoc]
        rw [e] at v2
        rcases Live.inv hr v2 with ⟨i, hrd, hp, hd⟩ | ⟨j, hj, hl, hd⟩
        · by_cases hpf : r ∈ P'.filterMap aliasDst
          · apply hd
            have hrd' : ReadAt ⟨par, P' ++ (K ++ (M ++ C ++ Qa)), fin⟩ i r := by rw [← e2]; exact hrd
            have h3 := read_fills a1 hrd' hpf
            rw [← e2] at h3
            exact h3
          · exact hd (front_defined a1 a4 hK (fun hn => hn.elim hs hpf) hrd)
        · apply hd
          show r ∈ par ++ (P' ++ K ++ (M ++ C ++ Qa)).filterMap aliasDst
          refine List.mem_append_right _ ?_
          simp only [List.filterMap_append, List.mem_append]
          exact Or.inl (Or.inr hK)
  · rcases Live.growN (· ∈ gb) key hr with hl | hn
    · exact Or.inr ⟨hg, h', List.mem_singleton.2 rfl, hl⟩
    · exact Or.inl hn

/-! ## 4. (ARG-ND), (ARG-NS) -/

set_option maxHeartbeats 1600000 in
/-- **The definitions of a block behind the step**: the block before has the same jumps, and what the block
defines behind it defined before, or is a new register or, at `o`, a register of `ga`. -/
theorem defsOfFront2 {s s' : GenSf TM} {Ea Eb F : List (LazyEnt LS)} {o : Nat} {ga gb : List Nat}
    (hF : FrontE Ea Eb o ga gb s s')
    (hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none) :
    ∀ k b', viewE (Eb ++ F) s' k = some b' → ∃ b, viewE (Ea ++ F) s k = some b ∧
      (∀ j, j ∈ getJmps b'.fin → j ∈ getJmps b.fin) ∧
      ∀ r ∈ blockDefs b', r ∈ blockDefs b ∨ (s.g.re ≤ r ∨ (k = o ∧ r ∈ ga)) := by
  classical
  have hsh := hF.home
  intro k b' hb'
  by_cases hk : k = 0
  · rw [hk, viewE_zero] at hb'; cases hb'
  · cases hraw : HoonMap.get s.g.blocks k with
    | none => rw [viewE_ne _ _ hk, hF.new k hraw] at hb'; cases hb'
    | some b =>
      obtain ⟨K, hbK, _, _, _, hda, hea⟩ := hF.blk k b hraw
      have hk0 : softHome s k = none := by simp [softHome, hnl k b hraw]
      have vb : viewE (Ea ++ F) s k = some ⟨b.par.map (unproxy s.g.cond),
          fillOps (entOwnL (Ea ++ F) s k) ++
            (b.body ++ (vwCels s.soft k ++ vwFills s.soft k)).map (renPole (unproxy s.g.cond)) ++
            fillOps (entSoftL (Ea ++ F) s k), renFin (unproxy s.g.cond) b.fin⟩ := by
        rw [viewE_ne _ _ hk, hraw, reqOps_eq]; rfl
      rw [viewE_ne _ _ hk, hbK, reqOps_eq, hF.cond, hF.soft] at hb'
      have hb'' : (⟨b.par.map (unproxy s.g.cond),
          fillOps (entOwnL (Eb ++ F) s' k) ++
            (K ++ b.body ++ (vwCels s.soft k ++ vwFills s.soft k)).map (renPole (unproxy s.g.cond)) ++
            fillOps (entSoftL (Eb ++ F) s' k), renFin (unproxy s.g.cond) b.fin⟩ : Blob) = b' :=
        Option.some.inj hb'
      subst hb''
      refine ⟨_, vb, fun j hj => hj, fun r hr => ?_⟩
      rcases mem_defs_view.1 hr with hp | ho | hL | hsf
      · exact Or.inl (mem_defs_view.2 (Or.inl hp))
      · -- a fill in front behind: (ENT-AT)
        obtain ⟨e, he, hh, hko, hx⟩ := mem_entOwnL.1 ho
        rcases List.mem_append.1 he with he | he
        · rcases hea r ⟨e, he, hko, hx⟩ with h | h | ⟨e0, he0, hko0, hx0⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl (mem_defs_view.2 (Or.inr (Or.inl (mem_entOwnL.2
              ⟨e0, List.mem_append_left _ he0, by rw [hko0]; exact hk0, hko0, hx0⟩))))
        · exact Or.inl (mem_defs_view.2 (Or.inr (Or.inl (mem_entOwnL.2
            ⟨e, List.mem_append_right _ he, by rw [← hsh]; exact hh, hko, hx⟩))))
      · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 hL
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hop
        rcases List.mem_append.1 hp0 with hKB | hCF
        · rcases List.mem_append.1 hKB with hK | hB
          · -- a destination of the front: (DEFS-AT)
            rw [aliasDst_renV] at hd
            cases hd0 : aliasDst p0 with
            | none => rw [hd0] at hd; cases hd
            | some d =>
              rw [hd0] at hd
              have hdK : d ∈ K.filterMap aliasDst := List.mem_filterMap.2 ⟨p0, hK, hd0⟩
              obtain ⟨hat, hfix⟩ := hda d hdK
              have erd : r = d := by
                have : some (unproxy s.g.cond d) = some r := hd
                rw [hfix] at this
                exact (Option.some.inj this).symm
              rw [erd]
              rcases hat with h | h | ⟨e, he, hko, hx⟩
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact Or.inl (mem_defs_view.2 (Or.inr (Or.inl (mem_entOwnL.2
                  ⟨e, List.mem_append_left _ he, by rw [hko]; exact hk0, hko, hx⟩))))
          · -- a destination of the old body
            exact Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inl (List.mem_filterMap.2
              ⟨renPole (unproxy s.g.cond) p0, List.mem_map_of_mem (List.mem_append_left _ hB), hd⟩)))))
        · -- the request ops are the same
          exact Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inl (List.mem_filterMap.2
            ⟨renPole (unproxy s.g.cond) p0, List.mem_map_of_mem (List.mem_append_right _ hCF), hd⟩)))))
      · -- a fill at the end: the entries at soft labels are kept
        obtain ⟨e, he, hh, hx⟩ := mem_entSoftL.1 hsf
        rw [hsh] at hh
        rcases List.mem_append.1 he with he | he
        · exact Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inr (mem_entSoftL.2
            ⟨e, List.mem_append_left _ ((hF.softE e (softHome_isSome hh)).1 he), hh, hx⟩)))))
        · exact Or.inl (mem_defs_view.2 (Or.inr (Or.inr (Or.inr (mem_entSoftL.2
            ⟨e, List.mem_append_right _ he, hh, hx⟩)))))

/-- **(ARG-ND) and (ARG-NS) of a step that puts fronts at blocks with entries behind**, from (DEFS-AT) and
(ENT-AT).  No jump of the view before passes a register at or above `re-gen` (`hargs`). -/
theorem argOfFront2 {s s' : GenSf TM} {Ea Eb F : List (LazyEnt LS)} {o : Nat} {ga gb X : List Nat}
    (hF : FrontE Ea Eb o ga gb s s')
    (hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none)
    (hargs : ∀ y b j r, viewE (Ea ++ F) s y = some b → j ∈ getJmps b.fin → some r ∈ j.args → r < s.g.re)
    (hND : ArgND (viewE (Ea ++ F) s)) (hNS : ArgNS (viewE (Ea ++ F) s) o (ga ++ X)) :
    ArgND (viewE (Eb ++ F) s') ∧ ArgNS (viewE (Eb ++ F) s') o (gb ++ X) := by
  have key := defsOfFront2 (F := F) hF hnl
  refine ⟨ArgND.of_defs hND (fun k r => s.g.re ≤ r ∨ (k = o ∧ r ∈ ga)) key ?_,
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
    · rcases hF.sure r h with h1 | h1
      · exact Or.inr (fun y b j hb hj hm => by have := hargs y b j r hb hj hm; omega)
      · exact Or.inl (List.mem_append_left _ h1)
    · exact Or.inl (List.mem_append_right _ h)

/-! ## 5. (SRC-ND), (SRC-AP) -/

/-- **(SRC-ND) of a step that puts fronts at blocks with entries behind.**  The step files no record and changes
no proxy; a source is an old register (`hsrcOld`); if it is a register of `ga`, the block of its bond does not
reach `o` (`hsrcG`; at `+copy`, `o` is the new block, which nothing jumps to). -/
theorem srcOfFront2 {s s' : GenSf TM} {Ea Eb F : List (LazyEnt LS)} {o : Nat} {ga gb : List Nat}
    (hF : FrontE Ea Eb o ga gb s s')
    (hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none)
    (hsrcOld : ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req → unproxy s.g.cond y.1 < s.g.re)
    (hsrcG : ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req → unproxy s.g.cond y.1 ∈ ga →
      ¬ GFrom (viewE (Ea ++ F) s) c o)
    (h0 : SrcNDv (viewE (Ea ++ F) s) s) : SrcNDv (viewE (Eb ++ F) s') s' := by
  have key := defsOfFront2 (F := F) hF hnl
  intro c e hc q hq hd
  rw [hF.soft] at hc
  rw [hF.cond] at hd
  obtain ⟨z, bz, hg, hz, hx⟩ := hd
  obtain ⟨b, hb, _, hdf⟩ := key z bz hz
  have hg0 : GFrom (viewE (Ea ++ F) s) c z := gFrom_congr (fun k bk hk => by
    obtain ⟨b0, h1, h2, _⟩ := key k bk hk
    exact ⟨b0, h1, fun j hj => ⟨j, h2 j hj, rfl⟩⟩) hg
  rcases hdf _ hx with h | h | ⟨hzo, hgs⟩
  · exact h0 c e hc q hq ⟨z, b, hg0, hb, h⟩
  · have := hsrcOld c e q hc hq; omega
  · rw [hzo] at hg0
    exact hsrcG c e q hc hq hgs hg0

/-- **(SRC-AP) of the step**: the calls, the soft labels, the proxies and the entries at soft labels are the
same. -/
theorem srcApOfFront2 {s s' : GenSf TM} {Ea Eb F : List (LazyEnt LS)} {o : Nat} {ga gb : List Nat}
    (hF : FrontE Ea Eb o ga gb s s') (h0 : SrcAp (Ea ++ F) s) : SrcAp (Eb ++ F) s' := by
  refine ⟨?_, h0.2.eq hF.cond hF.soft⟩
  have h0 := h0.1
  intro c e hc q hq e' he' hh
  rw [hF.soft] at hc
  rw [hF.home] at hh
  rw [hF.cond]
  refine h0 c e hc q hq e' ?_ hh
  rcases List.mem_append.1 he' with h | h
  · exact List.mem_append_left _ ((hF.softE e' (softHome_isSome hh)).1 h)
  · exact List.mem_append_right _ h

/-! ## 6. The second consumer -/

/-- **The three clauses of a step that puts fronts at blocks with entries behind, between the side before and
the side handed back** (`VwG`), from `FrontE`.  The other binders are facts of the state before: a block is no
soft label (`hnl`), no jump passes a register at or above `re-gen` (`hargs`), a source is an old register
(`hsrcOld`), and the block of a bond whose record has a source of `ga` does not reach `o` (`hsrcG`). -/
theorem VwG.ofFront2 {s s' : GenSf TM} {Ea Eb : List (LazyEnt LS)} {o : Nat} {ga gb : List Nat}
    (hF : FrontE Ea Eb o ga gb s s')
    (hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none)
    (hargs : ∀ k b, HoonMap.get s.g.blocks k = some b →
      ∀ j ∈ getJmps (renFin (unproxy s.g.cond) b.fin), ∀ r, some r ∈ j.args → r < s.g.re)
    (hsrcOld : ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req → unproxy s.g.cond y.1 < s.g.re)
    (hsrcG : ∀ F, FlightOK s F → ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req →
      unproxy s.g.cond y.1 ∈ ga → ¬ GFrom (viewE (Ea ++ F) s) c o)
    (hnj : ∀ y b0, HoonMap.get s.g.blocks y = some b0 → o ∉ finTargets b0.fin)
    (hso : HoonMap.get s.soft o = none)
    (hsp : ∀ l p, HoonMap.get s.sofp l = some p → (HoonMap.get s.soft p.o).isSome = true) :
    VwG s s' Ea o ga Eb o gb := by
  -- the new half of `src`: the step puts no block and keeps the ends, so no block jumps to `o` behind it
  have hnj' : ∀ y b0, HoonMap.get s'.g.blocks y = some b0 → o ∉ finTargets b0.fin := fun y b0 hb0 => by
    cases hr : HoonMap.get s.g.blocks y with
    | none => rw [hF.new y hr] at hb0; cases hb0
    | some b1 =>
      obtain ⟨K, hK, _⟩ := hF.blk y b1 hr
      rw [hK] at hb0
      cases hb0
      exact hnj y b1 hr
  have hso' : HoonMap.get s'.soft o = none := by rw [hF.soft]; exact hso
  have hsp' : ∀ l p, HoonMap.get s'.sofp l = some p → (HoonMap.get s'.soft p.o).isSome = true := by
    rw [hF.sofp, hF.soft]; exact hsp
  have hargsV : ∀ F y b j r, viewE (Ea ++ F) s y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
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
  exact ⟨fun F _ _ => LiveRel.ofFront2 hF hnl,
    fun F X _ _ _ _ hND hNS => argOfFront2 hF hnl (hargsV F) hND hNS,
    fun F X hFo _ _ _ h0 => ⟨⟨srcOfFront2 hF hnl hsrcOld (hsrcG F hFo) h0.1.1, srcApOfFront2 hF h0.1.2⟩,
      SrcNS.of_noJmp hnj' hso' _, EntFar.of_noJmp hsp' hnj' hso' _⟩⟩

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.read_fills
#print axioms Formalization.SkaModel.Total.LiveRel.ofFront2
#print axioms Formalization.SkaModel.Total.defsOfFront2
#print axioms Formalization.SkaModel.Total.argOfFront2
#print axioms Formalization.SkaModel.Total.srcOfFront2
#print axioms Formalization.SkaModel.Total.srcApOfFront2
#print axioms Formalization.SkaModel.Total.VwG.ofFront2
