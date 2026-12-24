import lemmas.RunS.RunVwMv
import lemmas.RunS.RunFrontVSite

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# An entry at a soft label read as two halves, and the consumer of a gate that fills at the bonds' blocks
(track W, run six, 2026-12-24)

Moved here VERBATIM from `RunFrontVMede.lean` (its sections 3 and 4) and from `RunFrontVColl.lean`
(`viewE_defs_noDef`, `sureRequireLook_opsV`), for the import order only: the site of `+lerf` (`RunSixSoft.lean`) stands below the
laws of `+mede` and of collapse, and its gate at a soft label is read by the same consumer
(`VwG.ofFrontMS`).  This file imports `RunVwMv.lean` (`MvG`) and `RunFrontVSite.lean` only.

0. `viewE_defs_noDef`: a register that no block of the view defines; `sureRequireLook_opsV`: the ops of the
   looks of a sure need as the ops of one front (both from `RunFrontVColl.lean`).
3. the halves `splB`, `splR`, `splBs`, `splRs`; `MvG.ofViewSplit`, `MvG.oneEnt`, `mvChain`.
4. `VwG.ofFrontMS` (kept sources), `VwG.ofFrontM` (no source: the soft gate of `+mede`).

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
open Lazy

/-- **A register that no block of the view defines**: no block of the state defines a register that stands for
it, no entry of the view names it, and no register of the need of a recorded request stands for it.  (The
twin of `viewE_defs_lt` of `RunVwSix.lean` for a register below `re-gen`.) -/
theorem viewE_defs_noDef {ents : List (LazyEnt LS)} {s : GenSf TM} {r : Nat}
    (hB : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ d ∈ b.par ++ blockDefs b, unproxy s.g.cond d ≠ r)
    (hR : ∀ c e, HoonMap.get s.soft c = some e → ∀ q ∈ e.req, ∀ z ∈ flattenNeed q.2.1,
      unproxy s.g.cond z ≠ r)
    (hE : ∀ e ∈ ents, r ∉ flattenNeed e.sure.ned) {k : Nat} {b : Blob}
    (hb : viewE ents s k = some b) : r ∉ blockDefs b := by
  intro hr
  by_cases hk : k = 0
  · rw [hk, viewE_zero] at hb; cases hb
  · rw [viewE_ne ents s hk] at hb
    cases hraw : HoonMap.get s.g.blocks k with
    | none => rw [hraw] at hb; cases hb
    | some b0 =>
      rw [hraw] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      simp only [blockDefs, List.mem_append, List.filterMap_append, fillOps_dst] at hr
      rcases hr with h | (h | h) | h
      · obtain ⟨x, hx, e⟩ := List.mem_map.1 h
        exact hB k b0 hraw x (List.mem_append_left _ hx) e
      · obtain ⟨e, he, _, _, hx⟩ := mem_entOwnL.1 h
        exact hE e he hx
      · obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 h
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
        have hren : aliasDst (renPole (unproxy s.g.cond) p0) = (aliasDst p0).map (unproxy s.g.cond) := by
          cases p0 <;> rfl
        rw [hren] at hd
        cases hd0 : aliasDst p0 with
        | none => rw [hd0] at hd; cases hd
        | some d =>
          rw [hd0] at hd
          have e : unproxy s.g.cond d = r := Option.some.inj hd
          rcases List.mem_append.1 hp0 with h1 | h1
          · refine hB k b0 hraw d (List.mem_append_right _ ?_) e
            simp only [blockDefs, List.mem_append]
            exact Or.inr (List.mem_filterMap.2 ⟨p0, h1, hd0⟩)
          · rw [reqOps_eq] at h1
            rcases List.mem_append.1 h1 with h1 | h1
            · obtain ⟨c, e0, y, _, _, _, rfl⟩ := mem_vwCels.1 h1
              cases hd0
            · obtain ⟨c, e0, y, z, hc, _, hy, hz, rfl⟩ := mem_vwFills.1 h1
              have ez : z = d := Option.some.inj hd0
              rw [← ez] at e
              exact hR c e0 hc y hy z hz e
      · obtain ⟨e, he, _, hx⟩ := mem_entSoftL.1 h
        exact hE e he hx

/-- **The ops of the looks of a sure need** (`+sure-require-look`) as the ops of one front (`OpsV` of
`RunVwSplit.lean`), against the registers of the need handed back. -/
theorem sureRequireLook_opsV {sur : Sure LS} {g g' : Gen TM} {ned' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((ned', lop), g')) (hnd : (flattenNeed sur.ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) :
    OpsV g.re (flattenNeed sur.ned) (flattenNeed ned') lop := by
  obtain ⟨hrd, hcov, _, _⟩ := sureRequireLook_rd h
  obtain ⟨_, _, _, hn, hp, _⟩ := sureRequireLook_sem sur g g' ned' lop h hnd hlt
  exact ⟨hrd, hcov, fun p hp' z hz => (hp p hp' z hz).imp id (fun h => h.1),
    fun ρ hρ => (hn ρ hρ).imp id (fun h => h.1)⟩

/-! ## 3. The view move of a part of the registers of an entry at a soft label

The gate of `+mede` fills a part `B` of the registers of an entry at a soft label in front of the block of the
BOND; the view before fills all of them at the end of the HEAD of the call.  So the entry is read as two: `splB`
at the block of the bond with the registers of `B`, `splR` at the label with the others (the view reads an entry
only through its label and the registers of its need).  `MvG.oneEnt` is the move of one entry, `mvChain` the
moves of a list, one entry at a time: the halves `splB` go to the front of the list, so that their fills stand in
front of the bond's block. -/

/-- A need with the given registers. -/
def needOfL : List Nat → Need
  | [] => Need.none
  | r :: l => Need.pair (Need.this r) (needOfL l)

theorem flatten_needOfL : ∀ l : List Nat, flattenNeed (needOfL l) = l
  | [] => rfl
  | r :: l => by
    show flattenNeed (Need.this r) ++ flattenNeed (needOfL l) = r :: l
    rw [flatten_needOfL l]; rfl

open Classical in
/-- The half of an entry that is read at the block `k`: its registers of `B`. -/
noncomputable def splB (B : Nat → Prop) (k : Nat) (e : LazyEnt LS) : LazyEnt LS :=
  ⟨k, e.way, ⟨needOfL ((flattenNeed e.sure.ned).filter fun r => decide (B r)), e.sure.lok⟩⟩

open Classical in
/-- The half of an entry that stays at its label: its registers that are not of `B`. -/
noncomputable def splR (B : Nat → Prop) (e : LazyEnt LS) : LazyEnt LS :=
  ⟨e.o, e.way, ⟨needOfL ((flattenNeed e.sure.ned).filter fun r => !decide (B r)), e.sure.lok⟩⟩

theorem mem_splB {B : Nat → Prop} {k : Nat} {e : LazyEnt LS} {r : Nat} :
    r ∈ flattenNeed (splB B k e).sure.ned ↔ r ∈ flattenNeed e.sure.ned ∧ B r := by
  simp [splB, flatten_needOfL, List.mem_filter]

theorem mem_splR {B : Nat → Prop} {e : LazyEnt LS} {r : Nat} :
    r ∈ flattenNeed (splR B e).sure.ned ↔ r ∈ flattenNeed e.sure.ned ∧ ¬ B r := by
  simp [splR, flatten_needOfL, List.mem_filter]

/-- The halves at the blocks of the bonds, of the entries at soft labels. -/
noncomputable def splBs (s : GenSf TM) (B : Nat → Prop) (E : List (LazyEnt LS)) : List (LazyEnt LS) :=
  E.filterMap fun e => (HoonMap.get s.sofp e.o).map fun p => splB B p.o e

/-- The entries, those at soft labels cut down to their registers that are not of `B`. -/
noncomputable def splRs (s : GenSf TM) (B : Nat → Prop) (E : List (LazyEnt LS)) : List (LazyEnt LS) :=
  E.map fun e => if (HoonMap.get s.sofp e.o).isSome = true then splR B e else e

theorem mem_splBs {s : GenSf TM} {B : Nat → Prop} {E : List (LazyEnt LS)} {x : LazyEnt LS} :
    x ∈ splBs s B E ↔ ∃ e ∈ E, ∃ p, HoonMap.get s.sofp e.o = some p ∧ x = splB B p.o e := by
  unfold splBs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    have h' : (HoonMap.get s.sofp e.o).map (fun p => splB B p.o e) = some x := h
    cases hp : HoonMap.get s.sofp e.o with
    | none => rw [hp] at h'; cases h'
    | some p => rw [hp] at h'; exact ⟨e, he, p, hp, (Option.some.inj h').symm⟩
  · rintro ⟨e, he, p, hp, rfl⟩
    refine ⟨e, he, ?_⟩
    show (HoonMap.get s.sofp e.o).map (fun p => splB B p.o e) = some (splB B p.o e)
    rw [hp]; rfl

theorem mem_splRs {s : GenSf TM} {B : Nat → Prop} {E : List (LazyEnt LS)} {x : LazyEnt LS} :
    x ∈ splRs s B E ↔ ∃ e ∈ E, (HoonMap.get s.sofp e.o = none ∧ x = e) ∨
      (∃ p, HoonMap.get s.sofp e.o = some p) ∧ x = splR B e := by
  unfold splRs
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, h⟩
    have h' : (if (HoonMap.get s.sofp e.o).isSome = true then splR B e else e) = x := h
    cases hp : HoonMap.get s.sofp e.o with
    | none => rw [hp] at h'; exact ⟨e, he, Or.inl ⟨hp, h'.symm⟩⟩
    | some p => rw [hp] at h'; exact ⟨e, he, Or.inr ⟨⟨p, hp⟩, h'.symm⟩⟩
  · rintro ⟨e, he, ⟨hp, rfl⟩ | ⟨⟨p, hp⟩, rfl⟩⟩
    · refine ⟨x, he, ?_⟩
      show (if (HoonMap.get s.sofp x.o).isSome = true then splR B x else x) = x
      rw [hp]; rfl
    · refine ⟨e, he, ?_⟩
      show (if (HoonMap.get s.sofp e.o).isSome = true then splR B e else e) = splR B e
      rw [hp]; rfl

/-- The block of the bond of the call of a soft label is no soft label. -/
theorem sofp_bond_none {s : GenSf TM} (hok : StOK s) {l : Nat} {p : SoftPart}
    (hp : HoonMap.get s.sofp l = some p) : HoonMap.get s.sofp p.o = none := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hok.sofp l p hp)
  obtain ⟨bk, hbk, _, _⟩ := (hok.dom.shape p.o c hc).bond
  cases hq : HoonMap.get s.sofp p.o with
  | none => rfl
  | some q => have := (hok.soft.lab p.o q hq).2; rw [hbk] at this; cases this

theorem entOwnL_one_nil {s : GenSf TM} {a : LazyEnt LS} {x : Nat} (h : softHome s a.o ≠ none ∨ a.o ≠ x) :
    entOwnL [a] s x = [] :=
  List.eq_nil_iff_forall_not_mem.2 (fun r hr => by
    obtain ⟨e', he', h1, h2, _⟩ := mem_entOwnL.1 hr
    rw [List.mem_singleton.1 he'] at h1 h2
    exact h.elim (fun h' => h' h1) (fun h' => h' h2))

theorem entSoftL_one_nil {s : GenSf TM} {a : LazyEnt LS} {x : Nat} (h : softHome s a.o ≠ some x) :
    entSoftL [a] s x = [] :=
  List.eq_nil_iff_forall_not_mem.2 (fun r hr => by
    obtain ⟨e', he', h1, _⟩ := mem_entSoftL.1 hr
    rw [List.mem_singleton.1 he'] at h1
    exact h h1)

theorem entOwnL_one {s : GenSf TM} {a : LazyEnt LS} (h : softHome s a.o = none) :
    entOwnL [a] s a.o = flattenNeed a.sure.ned := by
  show ([a].filter fun e => softHome s e.o == Option.none && e.o == a.o).flatMap
      (fun e => flattenNeed e.sure.ned) = _
  simp [h]

theorem entSoftL_one {s : GenSf TM} {a : LazyEnt LS} {x : Nat} (h : softHome s a.o = some x) :
    entSoftL [a] s x = flattenNeed a.sure.ned := by
  show ([a].filter fun e => softHome s e.o == some x).flatMap (fun e => flattenNeed e.sure.ned) = _
  simp [h]

set_option maxHeartbeats 1600000 in
/-- **Two views of one state that differ by where the registers `Rl` are filled**: the entries `E` fill them at
the end of the block `h` (entries at soft labels of the call whose head is `h`), the entries `E'` in front of the
block `k` of its bond (entries at `k`, in front of the others there).  The form of `MvG.ofView` on the lists of
registers of the two views. -/
theorem MvG.ofViewSplit {s : GenSf TM} {E E' : List (LazyEnt LS)} {h k : Nat} {Rl : List Nat}
    (hO : ∀ x, x ≠ k → entOwnL E' s x = entOwnL E s x)
    (hOk : entOwnL E' s k = Rl ++ entOwnL E s k)
    (hS : ∀ x, x ≠ h → entSoftL E' s x = entSoftL E s x)
    (hSh : ∀ r, r ∈ entSoftL E s h ↔ (r ∈ entSoftL E' s h ∨ r ∈ Rl))
    (hne : h ≠ k) (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hhd : ∃ b, HoonMap.get s.g.blocks h = some b ∧ b.fin = Termin.hop (jmp0 k))
    (hbk : ∃ b, HoonMap.get s.g.blocks k = some b)
    (hpred : ∀ x b, HoonMap.get s.g.blocks x = some b → k ∈ finTargets b.fin → x = h) :
    MvG (viewE E s) (viewE E' s) h k (fun r => r ∈ Rl) := by
  refine ⟨hne, fun x hxh hxk => ?_, ?_, ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, viewE_zero, viewE_zero]
    · rw [viewE_ne _ _ hx, viewE_ne _ _ hx, hO x hxk, hS x hxh]
  · obtain ⟨b, hb0, hfin⟩ := hhd
    refine ⟨b.par.map (unproxy s.g.cond),
      fillOps (entOwnL E s h) ++ (b.body ++ reqOps s.soft h).map (renPole (unproxy s.g.cond)),
      fillOps (entSoftL E s h), fillOps (entSoftL E' s h), ?_, ?_,
      fun op h1 => fillOps_reads h1, fun op h1 => fillOps_reads h1, fun r => ?_⟩
    · rw [viewE_ne _ _ hh0, hb0]
      simp only [Option.map_some]
      rw [hfin]; rfl
    · rw [viewE_ne _ _ hh0, hb0, hO h hne]
      simp only [Option.map_some]
      rw [hfin]; rfl
    · rw [fillOps_dst, fillOps_dst]
      exact hSh r
  · obtain ⟨b, hb0⟩ := hbk
    refine ⟨b.par.map (unproxy s.g.cond), fillOps Rl,
      fillOps (entOwnL E s k) ++ (b.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++
        fillOps (entSoftL E s k),
      renFin (unproxy s.g.cond) b.fin, ?_, ?_, fun op h1 => fillOps_reads h1, fun r => ?_⟩
    · rw [viewE_ne _ _ hk0, hb0]; rfl
    · rw [viewE_ne _ _ hk0, hb0, hOk, hS k (Ne.symm hne), fillOps_appV]
      simp only [Option.map_some, List.append_assoc]
    · rw [fillOps_dst]
  · intro x b j hbx hj hjk
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, viewE_zero] at hbx; cases hbx
    rw [viewE_ne _ _ hx0] at hbx
    cases hraw : HoonMap.get s.g.blocks x with
    | none => rw [hraw] at hbx; cases hbx
    | some b0 =>
      rw [hraw] at hbx
      have eb := Option.some.inj hbx
      subst eb
      have ht : j.there ∈ finTargets b0.fin := renFin_tgt hj
      rw [hjk] at ht
      exact hpred x b0 hraw ht

set_option maxHeartbeats 1600000 in
/-- **The move of one entry at a soft label**: among any entries in front (`A`) and behind (`Z`), the entry `e`
at a soft label of the call `c` against its two halves, `splB` at the block of the bond in front of all and
`splR` in the place of `e`. -/
theorem MvG.oneEnt {s : GenSf TM} (hok : StOK s) (B : Nat → Prop) {e : LazyEnt LS} {p : SoftPart} {c : SoftCall}
    (hp : HoonMap.get s.sofp e.o = some p) (hc : HoonMap.get s.soft p.o = some c) (A Z : List (LazyEnt LS)) :
    MvG (viewE (A ++ e :: Z) s) (viewE (splB B p.o e :: (A ++ splR B e :: Z)) s) c.head p.o
      (fun r => r ∈ flattenNeed (splB B p.o e).sure.ned) := by
  have sh := hok.dom.shape p.o c hc
  obtain ⟨bh, hbh, _, hfin⟩ := sh.head
  obtain ⟨bk, hbk, _, _⟩ := sh.bond
  have hne : c.head ≠ p.o := by have := sh.pos; omega
  have hk0 : p.o ≠ 0 := by have := sh.pos; omega
  have hh0 : c.head ≠ 0 := by have := sh.pos; omega
  have hlk : softHome s p.o = none := softHome_noneV (sofp_bond_none hok hp)
  have hhe : softHome s e.o = some c.head := softHome_ofV hp hc
  have hhR : softHome s (splR B e).o = some c.head := hhe
  have hkB : softHome s (splB B p.o e).o = none := hlk
  -- the own registers
  have o1 : ∀ x, entOwnL [e] s x = [] := fun x => entOwnL_one_nil (Or.inl (by rw [hhe]; simp))
  have o2 : ∀ x, entOwnL [splR B e] s x = [] := fun x => entOwnL_one_nil (Or.inl (by rw [hhR]; simp))
  have o3 : ∀ x, x ≠ p.o → entOwnL [splB B p.o e] s x = [] := fun x hx =>
    entOwnL_one_nil (Or.inr (fun h' => hx h'.symm))
  have o4 : entOwnL [splB B p.o e] s p.o = flattenNeed (splB B p.o e).sure.ned := entOwnL_one hkB
  have keyO : ∀ x, entOwnL (splB B p.o e :: (A ++ splR B e :: Z)) s x =
      entOwnL [splB B p.o e] s x ++ entOwnL (A ++ e :: Z) s x := by
    intro x
    show entOwnL ([splB B p.o e] ++ (A ++ ([splR B e] ++ Z))) s x =
      entOwnL [splB B p.o e] s x ++ entOwnL (A ++ ([e] ++ Z)) s x
    simp only [entOwnL_appV, o1 x, o2 x]
  -- the registers at soft labels
  have s1 : ∀ x, entSoftL [splB B p.o e] s x = [] := fun x => entSoftL_one_nil (by rw [hkB]; simp)
  have s2 : ∀ x, x ≠ c.head → entSoftL [e] s x = [] := fun x hx =>
    entSoftL_one_nil (by rw [hhe]; exact fun h' => hx (Option.some.inj h').symm)
  have s3 : ∀ x, x ≠ c.head → entSoftL [splR B e] s x = [] := fun x hx =>
    entSoftL_one_nil (by rw [hhR]; exact fun h' => hx (Option.some.inj h').symm)
  have s4 : entSoftL [e] s c.head = flattenNeed e.sure.ned := entSoftL_one hhe
  have s5 : entSoftL [splR B e] s c.head = flattenNeed (splR B e).sure.ned := entSoftL_one hhR
  have keyS : ∀ x, entSoftL (splB B p.o e :: (A ++ splR B e :: Z)) s x =
      entSoftL A s x ++ (entSoftL [splR B e] s x ++ entSoftL Z s x) := by
    intro x
    show entSoftL ([splB B p.o e] ++ (A ++ ([splR B e] ++ Z))) s x = _
    simp only [entSoftL_appV, s1 x, List.nil_append]
  have keyS0 : ∀ x, entSoftL (A ++ e :: Z) s x = entSoftL A s x ++ (entSoftL [e] s x ++ entSoftL Z s x) := by
    intro x
    show entSoftL (A ++ ([e] ++ Z)) s x = _
    simp only [entSoftL_appV]
  refine MvG.ofViewSplit (fun x hx => ?_) ?_ (fun x hx => ?_) (fun r => ?_) hne hh0 hk0 ⟨bh, hbh, hfin⟩
    ⟨bk, hbk⟩ (fun x b hb hin => ((hok.dom.pred x b hb p.o hin c hc).1).symm)
  · rw [keyO x, o3 x hx]; rfl
  · rw [keyO p.o, o4]
  · rw [keyS x, keyS0 x, s2 x hx, s3 x hx]
  · rw [keyS c.head, keyS0 c.head, s4, s5]
    simp only [List.mem_append, mem_splR, mem_splB]
    constructor
    · rintro (h1 | h1 | h1)
      · exact Or.inl (Or.inl h1)
      · by_cases hB : B r
        · exact Or.inr ⟨h1, hB⟩
        · exact Or.inl (Or.inr (Or.inl ⟨h1, hB⟩))
      · exact Or.inl (Or.inr (Or.inr h1))
    · rintro ((h1 | ⟨h1, _⟩ | h1) | ⟨h1, _⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h1)

set_option maxHeartbeats 1600000 in
/-- **The moves of a list of entries**, one entry at a time (`MvG.oneEnt`), among any entries `P` in front and
`F` behind: what the four transfers of `MvG` give, from the view of the entries to the view of their halves.
The fourth (the source clause) reads the first conjunct of (SRC-AP) over the entries that are moved. -/
theorem mvChain {s : GenSf TM} (hok : StOK s) (B : Nat → Prop) (F : List (LazyEnt LS)) :
    ∀ (E P : List (LazyEnt LS)),
      (∀ x r, Live (viewE (splBs s B E ++ (P ++ (splRs s B E ++ F))) s) x r →
        Live (viewE (P ++ (E ++ F)) s) x r) ∧
      (ArgND (viewE (P ++ (E ++ F)) s) → ArgND (viewE (splBs s B E ++ (P ++ (splRs s B E ++ F))) s)) ∧
      (∀ t X, ArgNS (viewE (P ++ (E ++ F)) s) t X →
        ArgNS (viewE (splBs s B E ++ (P ++ (splRs s B E ++ F))) s) t X) ∧
      ((∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, ∀ e ∈ E, softHome s e.o = some c.head →
          unproxy s.g.cond q.1 ∉ flattenNeed e.sure.ned) →
        SrcNDv (viewE (P ++ (E ++ F)) s) s →
        SrcNDv (viewE (splBs s B E ++ (P ++ (splRs s B E ++ F))) s) s)
  | [], P => ⟨fun x r h => h, fun h => h, fun t X h => h, fun _ h => h⟩
  | e :: E, P => by
    obtain ⟨i1, i2, i3, i4⟩ := mvChain hok B F E (P ++ [e])
    have eL : (P ++ [e]) ++ (E ++ F) = P ++ ((e :: E) ++ F) := by simp
    rw [eL] at i1 i2 i3 i4
    cases hp : HoonMap.get s.sofp e.o with
    | none =>
      have eB : splBs s B (e :: E) = splBs s B E := by simp [splBs, hp]
      have eR : splRs s B (e :: E) = e :: splRs s B E := by simp [splRs, hp]
      have eM : splBs s B E ++ ((P ++ [e]) ++ (splRs s B E ++ F)) =
          splBs s B (e :: E) ++ (P ++ (splRs s B (e :: E) ++ F)) := by rw [eB, eR]; simp
      rw [eM] at i1 i2 i3 i4
      exact ⟨i1, i2, i3, fun H h0 =>
        i4 (fun o c hc q hq e' he' => H o c hc q hq e' (List.mem_cons_of_mem _ he')) h0⟩
    | some p =>
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hok.sofp e.o p hp)
      have M := MvG.oneEnt hok B hp hc (splBs s B E ++ P) (splRs s B E ++ F)
      have eB : splBs s B (e :: E) = splB B p.o e :: splBs s B E := by simp [splBs, hp]
      have eR : splRs s B (e :: E) = splR B e :: splRs s B E := by simp [splRs, hp]
      have e1 : (splBs s B E ++ P) ++ e :: (splRs s B E ++ F) =
          splBs s B E ++ ((P ++ [e]) ++ (splRs s B E ++ F)) := by simp
      have e2 : splB B p.o e :: ((splBs s B E ++ P) ++ splR B e :: (splRs s B E ++ F)) =
          splBs s B (e :: E) ++ (P ++ (splRs s B (e :: E) ++ F)) := by rw [eB, eR]; simp
      rw [e1, e2] at M
      refine ⟨fun x r h => i1 x r (M.liveB h), fun h => M.argF (i2 h), fun t X h => M.nsF (i3 t X h),
        fun H h0 => M.srcF (i4 (fun o c hc q hq e' he' => H o c hc q hq e' (List.mem_cons_of_mem _ he')) h0)
          (fun c' hc' q hq hR => ?_)⟩
      rw [hc] at hc'
      cases hc'
      have hR' : unproxy s.g.cond q.1 ∈ flattenNeed (splB B p.o e).sure.ned := hR
      exact H p.o c hc q hq e List.mem_cons_self (softHome_ofV hp hc) (mem_splB.1 hR').1


/-! ## 4. The consumer of the soft gate of `+mede` -/

set_option maxHeartbeats 3200000 in
/-- **The three clauses of a gate that fills a part `B` of the registers of the entries at soft labels in front
of the blocks of the bonds and files records for the others** (the gate of `+mede`, Hoon 6062..6093, at
`sof ≠ ~`; the statement of VL 1 in `STOPS-2212-23.md` with `B` a set of registers).  The gate meets the entries
`ents` and the sure registers `gs` at `o` out of no register and hands back nothing; nothing jumps to `o`, and
`o` is no block of a bond.

`hsrcN` is the gate's own fact about the source of a record that it files (`+crash-need`, Hoon 6196..6199): a
new register, no proxy, defined by the front of the HEAD of the call only, and in the need of no new record.
With it the clause `hmede` of `srcOfFront` holds for riders whose registers are old: the block of the bond does
not reach the head of its call (`StOK.acyc`).  (`hmede` in the text of `VwG.ofFront`, over all riders, is not
provable here: a rider naming the new register at a block below the bond refutes it.)

Route: the entries are read as their halves (`splBs`, `splRs`; `mvChain`), then the components of
`VwG.ofFront` at the halves.  `hhome` is from `FlightApart` of the entries as they are. -/
theorem VwG.ofFrontMS {s s' : GenSf TM} {ents : List (LazyEnt LS)} {o : Nat} {gs sr : List Nat} (B : Nat → Prop)
    (fw : FrontW (· ∈ sr)
      (fun x ρ => ((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) ∨
        (FrDs s.sofp ents x ρ ∧ B ρ))
      (fun c ρ => FrDs s.sofp ents c ρ ∧ ¬ B ρ) s s')
    (hok : StOK s)
    (hsp : ∀ l, HoonMap.get s'.sofp l = HoonMap.get s.sofp l ∨
      (HoonMap.get s'.sofp l = none ∧ ∃ q ∈ ents, q.o = l))
    (hso : HoonMap.get s.soft o = none)
    (hnj : ∀ k b, HoonMap.get s.g.blocks k = some b → o ∉ finTargets b.fin)
    (hsrcN : ∀ c e R y, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } → y ∈ R →
      s.g.re ≤ y.1 ∧ HoonMap.get s'.g.cond y.1 = none ∧
      (∀ x b K, HoonMap.get s.g.blocks x = some b →
        HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ → y.1 ∈ K.filterMap aliasDst →
        x = e.head) ∧
      ∀ c2 e2 R2 y2, HoonMap.get s.soft c2 = some e2 →
        HoonMap.get s'.soft c2 = some { e2 with req := R2 ++ e2.req } → y2 ∈ R2 →
        y.1 ∉ flattenNeed y2.2.1)
    (hsr : ∀ r ∈ sr, r ∈ gs)
    (hnd : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, d ∉ sr)
    (hndR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, ρ ∉ sr)
    (hsrD : ∀ r ∈ sr, NoDB s.g r ∧
      (∀ c e, HoonMap.get s.soft c = some e → ∀ q ∈ e.req, ∀ z ∈ flattenNeed q.2.1,
        unproxy s.g.cond z ≠ r) ∧
      ∀ e ∈ ents, r ∉ flattenNeed e.sure.ned) :
    VwG s s' ents o gs [] o sr := by
  classical
  obtain ⟨Es, hEs⟩ : ∃ Es, Es = splBs s B ents ++ splRs s B ents := ⟨_, rfl⟩
  have hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none := fun k b hb => by
    cases hp : HoonMap.get s.sofp k with
    | none => rfl
    | some p => rw [(hok.soft.lab k p hp).2] at hb; cases hb
  -- the halves
  have hmem : ∀ x, x ∈ Es → (∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ x = splB B p.o e) ∨
      (∃ e ∈ ents, HoonMap.get s.sofp e.o = none ∧ x = e) ∨
      (∃ e ∈ ents, (∃ p, HoonMap.get s.sofp e.o = some p) ∧ x = splR B e) := by
    intro x hx
    rw [hEs] at hx
    rcases List.mem_append.1 hx with h | h
    · exact Or.inl (mem_splBs.1 h)
    · obtain ⟨e, he, h1 | h1⟩ := mem_splRs.1 h
      · exact Or.inr (Or.inl ⟨e, he, h1⟩)
      · exact Or.inr (Or.inr ⟨e, he, h1⟩)
  have hinB : ∀ e ∈ ents, ∀ p, HoonMap.get s.sofp e.o = some p → splB B p.o e ∈ Es := fun e he p hp => by
    rw [hEs]; exact List.mem_append_left _ (mem_splBs.2 ⟨e, he, p, hp, rfl⟩)
  have hinP : ∀ e ∈ ents, HoonMap.get s.sofp e.o = none → e ∈ Es := fun e he hp => by
    rw [hEs]; exact List.mem_append_right _ (mem_splRs.2 ⟨e, he, Or.inl ⟨hp, rfl⟩⟩)
  have hinR : ∀ e ∈ ents, ∀ p, HoonMap.get s.sofp e.o = some p → splR B e ∈ Es := fun e he p hp => by
    rw [hEs]; exact List.mem_append_right _ (mem_splRs.2 ⟨e, he, Or.inr ⟨⟨p, hp⟩, rfl⟩⟩)
  have hsub : ∀ x ∈ Es, ∀ r ∈ flattenNeed x.sure.ned, ∃ e ∈ ents, r ∈ flattenNeed e.sure.ned := by
    intro x hx r hr
    rcases hmem x hx with ⟨e, he, p, _, ex⟩ | ⟨e, he, _, ex⟩ | ⟨e, he, _, ex⟩
    · rw [ex] at hr; exact ⟨e, he, (mem_splB.1 hr).1⟩
    · rw [ex] at hr; exact ⟨e, he, hr⟩
    · rw [ex] at hr; exact ⟨e, he, (mem_splR.1 hr).1⟩
  -- the requests of the halves are the requests that the gate meets
  have hCto : ∀ x ρ, ((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ Es, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) →
      (((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) ∨
        (FrDs s.sofp ents x ρ ∧ B ρ)) := by
    rintro x ρ (h | ⟨e', he', heo, hρ⟩)
    · exact Or.inl (Or.inl h)
    · rcases hmem e' he' with ⟨e, he, p, hp, ex⟩ | ⟨e, he, _, ex⟩ | ⟨e, he, _, ex⟩
      · rw [ex] at heo hρ
        obtain ⟨h1, h2⟩ := mem_splB.1 hρ
        exact Or.inr ⟨⟨e, he, p, hp, heo, h1⟩, h2⟩
      · rw [ex] at heo hρ
        exact Or.inl (Or.inr ⟨e, he, heo, hρ⟩)
      · rw [ex] at heo hρ
        exact Or.inl (Or.inr ⟨e, he, heo, (mem_splR.1 hρ).1⟩)
  have hCfrom : ∀ x b, HoonMap.get s.g.blocks x = some b → ∀ ρ,
      (((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) ∨
        (FrDs s.sofp ents x ρ ∧ B ρ)) →
      ((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ Es, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) := by
    rintro x b hb ρ ((h | ⟨e, he, heo, hρ⟩) | ⟨⟨e, he, p, hp, hpo, hρ⟩, hB⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, hinP e he (by rw [heo]; exact hnl x b hb), heo, hρ⟩
    · exact Or.inr ⟨splB B p.o e, hinB e he p hp, hpo, mem_splB.2 ⟨hρ, hB⟩⟩
  have hD : ∀ c ρ,
      (∃ e ∈ Es, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned) ↔
      (FrDs s.sofp ents c ρ ∧ ¬ B ρ) := by
    intro c ρ
    constructor
    · rintro ⟨e', he', p', hp', hc', hρ⟩
      rcases hmem e' he' with ⟨e, he, p, hp, ex⟩ | ⟨e, he, hp, ex⟩ | ⟨e, he, _, ex⟩
      · rw [ex] at hp'
        have h1 : HoonMap.get s.sofp p.o = some p' := hp'
        rw [sofp_bond_none hok hp] at h1; cases h1
      · rw [ex, hp] at hp'; cases hp'
      · rw [ex] at hp' hρ
        obtain ⟨h1, h2⟩ := mem_splR.1 hρ
        exact ⟨⟨e, he, p', hp', hc', h1⟩, h2⟩
    · rintro ⟨⟨e, he, p, hp, hpo, hρ⟩, hnB⟩
      exact ⟨splR B e, hinR e he p hp, p, hp, hpo, mem_splR.2 ⟨hρ, hnB⟩⟩
  have fv : FrontV (· ∈ sr)
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ Es, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ Es, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s' := fw.fv.mono hCto (fun c ρ => (hD c ρ).1)
  have fa : FrontAt
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ Es, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ Es, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s' :=
    ⟨fun x b K hb hb' d hd => (fw.fa.blk x b K hb hb' d hd).imp id (hCfrom x b hb d),
      fun c e R he he' y hy ρ hρ => (fw.fa.req c e R he he' y hy ρ hρ).imp id (hD c ρ).2⟩
  have hhome := fw.hhome hsp
  have hargsV : ∀ F y b j r, viewE (Es ++ F) s y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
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
        exact hargs_ok hok y b0 hraw j hj r hr
  have hnj' : ∀ y b0, HoonMap.get s'.g.blocks y = some b0 → o ∉ finTargets b0.fin := fun y b0 hb0 => by
    cases hr : HoonMap.get s.g.blocks y with
    | none => rw [fw.fv.new y hr] at hb0; cases hb0
    | some b1 =>
      obtain ⟨K, hK, _⟩ := fw.fv.blk y b1 hr
      rw [hK] at hb0
      cases hb0
      exact hnj y b1 hr
  -- the view of the entries against the view of their halves
  have ch : ∀ F : List (LazyEnt LS),
      (∀ x r, Live (viewE (Es ++ F) s) x r → Live (viewE (ents ++ F) s) x r) ∧
      (ArgND (viewE (ents ++ F) s) → ArgND (viewE (Es ++ F) s)) ∧
      (∀ t X, ArgNS (viewE (ents ++ F) s) t X → ArgNS (viewE (Es ++ F) s) t X) ∧
      ((∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, ∀ e ∈ ents, softHome s e.o = some c.head →
          unproxy s.g.cond q.1 ∉ flattenNeed e.sure.ned) →
        SrcNDv (viewE (ents ++ F) s) s → SrcNDv (viewE (Es ++ F) s) s) := by
    intro F
    have h0 := mvChain hok B F ents []
    have eA : splBs s B ents ++ ([] ++ (splRs s B ents ++ F)) = Es ++ F := by rw [hEs]; simp
    rw [eA] at h0
    simpa only [List.nil_append] using h0
  refine ⟨fun F hFo hFa => ?_, fun F X hFo hFa hFr hX hND hNS => ?_, fun F X hFo hFa hFr hX h0 => ?_⟩
  · -- (LIVE-REL)
    intro h' hh' r hr
    rcases LiveRel.ofFront fv fw.hsn (fw.hu hok) fw.hnpK fw.hnpR (hhome F hFo hFa) h' hh' r hr with
      h1 | ⟨h1, t, ht, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, t, ht, (ch F).1 t r h2⟩
  · -- (ARG-ND), (ARG-NS)
    exact argOfFront fv fa fw.hsn (fw.hu hok) fw.hnpK fw.hnpR (hhome F hFo hFa) hnl (hargsV F)
      (fun r hr => Or.inr (hsr r hr)) ((ch F).2.1 hND) ((ch F).2.2.1 o (gs ++ X) hNS)
  · -- (SRC-ND), (SRC-AP); the new half is free behind: nothing jumps to `o`, no block of a bond
    have hFr1 : ∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re := fun e he r hr => (hFr e he r hr).1
    have hFr' : ∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re ∧ r ∉ sideRegs Es gs :=
      fun e he r hr => ⟨(hFr e he r hr).1, fun hm => (hFr e he r hr).2 (by
        rcases mem_sideRegs.1 hm with h | ⟨q, hq, h⟩
        · exact mem_sideRegs.2 (Or.inl h)
        · exact mem_sideRegs.2 (Or.inr (hsub q hq r h)))⟩
    have S1 : SrcNDv (viewE (Es ++ F) s) s :=
      (ch F).2.2.2 (fun o' c hc q hq e he => h0.1.2.1 o' c hc q hq e (List.mem_append_left _ he)) h0.1.1
    have Sa1 : SrcAp (Es ++ F) s := by
      refine ⟨fun o' c hc q hq e' he' hh' hm => ?_, h0.1.2.2⟩
      rcases List.mem_append.1 he' with h1 | h1
      · rcases hmem e' h1 with ⟨e, he, p, hp, ex⟩ | ⟨e, he, _, ex⟩ | ⟨e, he, _, ex⟩
        · rw [ex] at hh'
          have h2 : softHome s p.o = some c.head := hh'
          rw [softHome_noneV (sofp_bond_none hok hp)] at h2; cases h2
        · rw [ex] at hh' hm
          exact h0.1.2.1 o' c hc q hq e (List.mem_append_left _ he) hh' hm
        · rw [ex] at hh' hm
          exact h0.1.2.1 o' c hc q hq e (List.mem_append_left _ he) hh' (mem_splR.1 hm).1
      · exact h0.1.2.1 o' c hc q hq e' (List.mem_append_right _ h1) hh' hm
    -- the source of a new record is defined by nothing at or below the block of its bond
    have hmedeF : ∀ c e R y, HoonMap.get s.soft c = some e →
        HoonMap.get s'.soft c = some { e with req := R ++ e.req } → y ∈ R →
        unproxy s'.g.cond y.1 ∉ sr → ¬ DefB (viewE F s') c (unproxy s'.g.cond y.1) := by
      intro c e R y hc hc' hy _ hd
      obtain ⟨hge, hnc, honce, hnr⟩ := hsrcN c e R y hc hc' hy
      rw [unproxy_fix hnc] at hd
      obtain ⟨z, bz, hg, hz, hdz⟩ := hd
      obtain ⟨rank, hrank, _⟩ := hok.acyc
      have hrk : ∀ o1 b1 j, viewE F s' o1 = some b1 → j ∈ getJmps b1.fin → rank j.there < rank o1 := by
        intro o1 b1 j hb1 hj
        have h0' : o1 ≠ 0 := fun h0' => by rw [h0', viewE_zero] at hb1; cases hb1
        rw [viewE_ne _ _ h0'] at hb1
        cases hraw : HoonMap.get s.g.blocks o1 with
        | none => rw [fw.fv.new o1 hraw] at hb1; cases hb1
        | some b0 =>
          obtain ⟨K, hK, _⟩ := fw.fv.blk o1 b0 hraw
          rw [hK] at hb1
          simp only [Option.map_some, Option.some.injEq] at hb1
          subst hb1
          exact hrank o1 b0 hraw _ (renFin_tgt hj)
      have rk : ∀ x1 z1, GFrom (viewE F s') x1 z1 → rank z1 ≤ rank x1 := by
        intro x1 z1 hgg
        induction hgg with
        | refl x => exact Nat.le_refl _
        | step hb hj _ ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (hrk _ _ _ hb hj))
      have hle := rk c z hg
      obtain ⟨bh, hbh, _, hfin⟩ := (hok.dom.shape c e hc).head
      have hlt : rank c < rank e.head := hrank e.head bh hbh c (by rw [hfin]; simp [finTargets, jmp0])
      have hz0 : z ≠ 0 := fun h0' => by rw [h0', viewE_zero] at hz; cases hz
      rw [viewE_ne _ _ hz0] at hz
      cases hraw : HoonMap.get s.g.blocks z with
      | none => rw [fw.fv.new z hraw] at hz; cases hz
      | some b0 =>
        obtain ⟨K, hK, _⟩ := fw.fv.blk z b0 hraw
        rw [hK] at hz
        simp only [Option.map_some, Option.some.injEq] at hz
        subst hz
        simp only [blockDefs, List.mem_append, List.filterMap_append, fillOps_dst] at hdz
        rcases hdz with h | (h | h) | h
        · obtain ⟨x, hx, e0⟩ := List.mem_map.1 h
          have h1 := hok.defs z b0 hraw x (List.mem_append_left _ hx)
          have h2 := unproxy_lt hok h1
          rw [fw.old h1] at e0
          omega
        · obtain ⟨e1, he1, _, _, hx⟩ := mem_entOwnL.1 h
          have := hFr1 e1 he1 _ hx
          omega
        · obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 h
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
          rw [aliasDst_renV] at hd
          cases hd0 : aliasDst p0 with
          | none => rw [hd0] at hd; cases hd
          | some d =>
            rw [hd0] at hd
            have e0 : unproxy s'.g.cond d = y.1 := Option.some.inj hd
            rcases List.mem_append.1 hp0 with h1 | h1
            · rcases List.mem_append.1 h1 with h2 | h2
              · have hdK : d ∈ K.filterMap aliasDst := List.mem_filterMap.2 ⟨p0, h2, hd0⟩
                rw [fw.hnpK z b0 K hraw hK d hdK] at e0
                have ez := honce z b0 K hraw hK (by rw [← e0]; exact hdK)
                rw [ez] at hle
                omega
              · have h3 := hok.defs z b0 hraw d (List.mem_append_right _ (by
                  simp only [blockDefs, List.mem_append]
                  exact Or.inr (List.mem_filterMap.2 ⟨p0, h2, hd0⟩)))
                have h4 := unproxy_lt hok h3
                rw [fw.old h3] at e0
                omega
            · rw [reqOps_eq] at h1
              rcases List.mem_append.1 h1 with h1 | h1
              · obtain ⟨c2, e2, y2, _, _, _, rfl⟩ := mem_vwCels.1 h1
                cases hd0
              · obtain ⟨c2, e2', y2, ρ, hc2', _, hy2, hρ, rfl⟩ := mem_vwFills.1 h1
                have ez : ρ = d := Option.some.inj hd0
                subst ez
                cases hs2 : HoonMap.get s.soft c2 with
                | none => rw [fw.soft_new c2 hs2] at hc2'; cases hc2'
                | some e2 =>
                  obtain ⟨R2, hR2, _, _⟩ := fw.fv.req c2 e2 hs2
                  rw [hR2] at hc2'
                  cases hc2'
                  have hy2' : y2 ∈ R2 ++ e2.req := hy2
                  rcases List.mem_append.1 hy2' with h4 | h4
                  · rw [fw.hnpR c2 e2 R2 hs2 hR2 y2 h4 ρ hρ] at e0
                    exact hnr c2 e2 R2 y2 hs2 hR2 h4 (by rw [← e0]; exact hρ)
                  · have h5 := (hok.soft.req c2 e2 hs2 y2 h4).2 ρ hρ
                    have h6 := unproxy_lt hok h5
                    rw [fw.old h5] at e0
                    omega
        · obtain ⟨e1, he1, _, hx⟩ := mem_entSoftL.1 h
          have := hFr1 e1 he1 _ hx
          omega
    -- a kept source is defined by no block of the view: nothing of the state defines it, no entry names it
    have hsrDF : ∀ r ∈ sr, ∀ c, (HoonMap.get s.soft c).isSome = true → ¬ DefB (viewE (Es ++ F) s) c r := by
      intro r hr c _ hd
      obtain ⟨z, bz, _, hz, hd⟩ := hd
      obtain ⟨h1, h2, h3⟩ := hsrD r hr
      exact viewE_defs_noDef h1 h2 (fun e he => (List.mem_append.1 he).elim
        (fun h hm => by
          obtain ⟨e0, he0, hm0⟩ := hsub e h r hm
          exact h3 e0 he0 hm0)
        (fun h hm => (hFr e h r hm).2 (mem_sideRegs.2 (Or.inl (hsr r hr))))) hz hd
    exact ⟨⟨srcOfFront fv fa fw.hsn (fw.hu hok) fw.hnpK fw.hnpR (hhome F hFo hFa) hnl
        hnd hndR
        (fun c e y hc hy => fw.old (hok.soft.req c e hc y hy).1)
        (fun c e y hc hy => unproxy_lt hok (hok.soft.req c e hc y hy).1)
        (fun c e y hc _ _ _ => noReach_fresh (fun h => by rw [h, hso] at hc; cases hc) hnj)
        hsrDF hmedeF S1,
      srcApOfFront fv fa fw.hsn fw.hnpK (hhome F hFo hFa) (fun r hr => Or.inr (hsr r hr))
        (fun c e y hc hy => fw.old (hok.soft.req c e hc y hy).1) hFr' Sa1 (fw.reqNP hok)⟩,
      SrcNS.of_noJmp hnj' (fw.soft_new o hso) _, EntFar.nil _ _ _⟩

/-- **The consumer of the soft gate of `+mede`**: `VwG.ofFrontMS` with no source (nothing is handed back). -/
theorem VwG.ofFrontM {s s' : GenSf TM} {ents : List (LazyEnt LS)} {o : Nat} {gs : List Nat} (B : Nat → Prop)
    (fw : FrontW (fun _ => False)
      (fun x ρ => ((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) ∨
        (FrDs s.sofp ents x ρ ∧ B ρ))
      (fun c ρ => FrDs s.sofp ents c ρ ∧ ¬ B ρ) s s')
    (hok : StOK s)
    (hsp : ∀ l, HoonMap.get s'.sofp l = HoonMap.get s.sofp l ∨
      (HoonMap.get s'.sofp l = none ∧ ∃ q ∈ ents, q.o = l))
    (hso : HoonMap.get s.soft o = none)
    (hnj : ∀ k b, HoonMap.get s.g.blocks k = some b → o ∉ finTargets b.fin)
    (hsrcN : ∀ c e R y, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } → y ∈ R →
      s.g.re ≤ y.1 ∧ HoonMap.get s'.g.cond y.1 = none ∧
      (∀ x b K, HoonMap.get s.g.blocks x = some b →
        HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ → y.1 ∈ K.filterMap aliasDst →
        x = e.head) ∧
      ∀ c2 e2 R2 y2, HoonMap.get s.soft c2 = some e2 →
        HoonMap.get s'.soft c2 = some { e2 with req := R2 ++ e2.req } → y2 ∈ R2 →
        y.1 ∉ flattenNeed y2.2.1) :
    VwG s s' ents o gs [] o [] :=
  VwG.ofFrontMS B (fw.monoS (S' := fun ρ => ρ ∈ ([] : List Nat)) (fun _ h => h.elim)) hok hsp hso hnj hsrcN
    (fun r hr => by cases hr) (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ h => by cases h)
    (fun r hr => by cases hr)


end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.viewE_defs_noDef
#print axioms Formalization.SkaModel.Total.sureRequireLook_opsV
#print axioms Formalization.SkaModel.Total.MvG.oneEnt
#print axioms Formalization.SkaModel.Total.mvChain
#print axioms Formalization.SkaModel.Total.VwG.ofFrontMS
#print axioms Formalization.SkaModel.Total.VwG.ofFrontM
