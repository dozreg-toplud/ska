import lemmas.Ska.DFEndFork

/-! # `DFG` through the hop join of `%6` (track O51n)

`hopJoin` emits the kids' hops `y → th0`, `n → th1` (at `bo`, `bo + 1`) and regroups the stack: the two kids and
the third element `(G, R)` (a goal `%pick` or `%done`) become one element `(pick y n, X :: R)`, whose rider `X`
has the fork entries `(y, l0)`, `(n, l1)`; the riders `R` move from `G`'s targets to `y` and `n`.  The kids'
targets need not be entries: at 8 of 263 calls (registered corpus and the 396 witnesses, scratch
`track-o51/n/m3.log`) one kid's target is a target of `G` (a constant branch at `%pick`) that the other kid's
code reaches.  So `dfGS_hopJoin` reads `DFOrph`'s alternatives at both kids' targets from the premise
`JoinKid` (KIND: run fact; EXECUTED, `track-o51/n/m4.lean`, 263 of 263), with the reach facts that keep the kills
of the regrouped stack equal to the old ones along the walks that matter. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The pairs of the joined element's trees. -/
theorem mem_elEs_join {Γ : Type} (y n : Nat) (l0 l1 : Lazy S) (R : List (Lazy S)) (γ : Γ) (p : Nat × Lazy S) :
    p ∈ elEs ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) : GEl S Γ) ↔
      (((p = (y, mk Sure.bunt [((y, l0), (n, l1))] []) ∨ p = (n, mk Sure.bunt [((y, l0), (n, l1))] [])) ∨
        (p = (y, l0) ∨ p ∈ entries l0) ∨ p = (n, l1) ∨ p ∈ entries l1) ∨
      ∃ a, a ∈ R ∧ ((p = (y, a) ∨ p = (n, a)) ∨ p ∈ entries a)) := by
  simp only [elEs, gTree, List.flatMap_cons, riderEs, gTgts, jmp0, entries, bondEntries, forkEntries,
    List.mem_append, List.mem_cons, List.mem_flatMap, List.map_cons, List.map_nil, List.nil_append,
    List.append_nil, List.not_mem_nil, or_false]

/-- The pairs of a goal's element when the goal is no `%next`: its riders' at its targets and their entries. -/
theorem mem_elEs_nn {Γ : Type} {G : CGoalL S} (hG : ∀ laz th, G ≠ CGoalL.next laz th) (R : List (Lazy S)) (γ : Γ)
    (p : Nat × Lazy S) :
    p ∈ elEs ((G, R, γ) : GEl S Γ) ↔ ∃ a, a ∈ R ∧ ((∃ x, x ∈ gTgts G ∧ (x, a) = p) ∨ p ∈ entries a) := by
  cases G with
  | next laz th => exact absurd rfl (hG laz th)
  | _ => simp only [elEs, gTree, riderEs, List.mem_append, List.mem_flatMap, List.mem_map, List.nil_append,
      List.not_mem_nil, false_or]

/-- The pairs of a kid's element. -/
theorem mem_elEs_kid {Γ : Type} (l : Lazy S) (th : Jmp) (γ : Γ) (p : Nat × Lazy S) :
    p ∈ elEs ((CGoalL.next l th, [], γ) : GEl S Γ) ↔ p = (th.there, l) ∨ p ∈ entries l := by
  simp [elEs, gTree, treeEs]

/-- A hop block with no register in its body and no argument: no first read, no definition. -/
theorem quiet_hop {bb : Blob} {th : Jmp} (hp : bb.par = [])
    (hbd : ∀ op ∈ bb.body, aliasDst op = Option.none ∧ aliasReads op = []) (hf : bb.fin = Termin.hop th)
    (hth : th.args = []) (z : Nat) : ¬ BlockRF (post [] bb) z ∧ z ∉ blockDefs (post [] bb) := by
  have hq : ∀ op ∈ (post [] bb).body, aliasDst op = Option.none ∧ aliasReads op = [] := by
    simp only [post, List.append_nil]; exact hbd
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => ?_⟩
  · rcases h with h | ⟨-, h⟩
    · exact not_opsRF_of_reads _ (fun op hop => (hq op hop).2) z h
    · simp [post, hf, finRegs, jmpRegs, hth] at h
  · rcases mem_blockDefs.mp h with h | h
    · simp [post, hp] at h
    · obtain ⟨op, hop, hd⟩ := mem_defsOf.mp h
      rw [(hq op hop).1] at hd; cases hd

/-- **The premise of `dfGS_hopJoin`** (track O51n; KIND: run fact; EXECUTED, scratch `track-o51/n/m4.lean`, `m5.lean`
(`hjCk`), at 263 of 263 hop joins of the registered compiles and the 396 witnesses of `MeanForkCheck`), at the
stack `P` = the two kids over `(G, R)` over `Gs`:
* `bd0`, `bd1`: the hops' bodies have no register (they are empty: `⟨[], [], hop _⟩`);
* `gnx`: `G` is no `%next` (the join runs at the other goals); `done`: at `%done` there is no rider (every `%done`
  goal runs with none);
* `alt`: `DFOrph`'s two alternatives hold at BOTH kids' targets, entries or not, with the pending keys' targets
  among `Gs`'s (`T1L`; `DFOrph` gives it at a kid target that is an entry, except the witness's place);
* `cross0`, `cross1`: a kid's target that the other kid's target reaches has a root with no register (`T2b`, the
  targets are distinct at all calls);
* `goal`: every target of `G` is reached from a kid's target (`T4`);
* `low`: a target of `Gs` that reaches a kid's target or a target of `G` is reached from a kid's target or from a
  jump of a target of `Gs` (it is no entry after the join: `T3` with `T4`). -/
structure JoinKid {Γ : Type} (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (R : List (Lazy S))
    (P Gs : List (GEl S Γ)) (s : GenSf Map) : Prop where
  bd0 : ∀ op ∈ b0.body, aliasDst op = Option.none ∧ aliasReads op = []
  bd1 : ∀ op ∈ b.body, aliasDst op = Option.none ∧ aliasReads op = []
  gnx : ∀ laz th, G ≠ CGoalL.next laz th
  done : G = CGoalL.done → R = []
  alt : ∀ t, t = th0.there ∨ t = th1.there → ∀ bl, Post (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks bl →
    ∀ z, LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) (fun x y => unproxy s.g.cond y ∈ elsV P x) t z →
      OrphA P s.g s.soft z ∨ (unproxy s.g.cond z ≠ z ∧ ∃ e' ∈ Gs, ∃ t' ∈ gTgts e'.1, ¬ GEntry s.g.blocks P t' ∧
        RFrom s.g.blocks t t' ∧
        LiveK (mapVals (augBlob (keysTo s.g.cond)) bl) (fun x y => unproxy s.g.cond y ∈ elsV P x) t' z)
  cross0 : RFrom s.g.blocks th1.there th0.there → flattenNeed l0.sure.ned = []
  cross1 : RFrom s.g.blocks th0.there th1.there → flattenNeed l1.sure.ned = []
  goal : ∀ x ∈ gTgts G, RFrom s.g.blocks th0.there x ∨ RFrom s.g.blocks th1.there x
  low : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, ∀ x, RFrom s.g.blocks t x → (x = th0.there ∨ x = th1.there ∨ x ∈ gTgts G) →
    RFrom s.g.blocks th0.there t ∨ RFrom s.g.blocks th1.there t ∨
      ∃ e' ∈ Gs, ∃ t' ∈ gTgts e'.1, ∃ (b' : Blob) (j : Jmp), HoonMap.get s.g.blocks t' = some b' ∧
        j ∈ getJmps b'.fin ∧ RFrom s.g.blocks j.there t

/-- The stack before the join: the kids over `(G, R)` over `Gs`. -/
abbrev joinP {Γ : Type} (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (R : List (Lazy S)) (γ0 γ1 γ : Γ)
    (Gs : List (GEl S Γ)) : List (GEl S Γ) :=
  (CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs

/-- The stack after the join. -/
abbrev joinQ {Γ : Type} (y n : Nat) (l0 l1 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    List (GEl S Γ) :=
  (CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs

/-- A hop block with no register in its body defines nothing. -/
theorem quiet_defs {bb : Blob} (hp : bb.par = []) (hbd : ∀ op ∈ bb.body, aliasDst op = Option.none ∧ aliasReads op = [])
    (z : Nat) : z ∉ blockDefs bb := fun h => by
  rcases mem_blockDefs.mp h with h | h
  · rw [hp] at h; cases h
  · obtain ⟨op, hop, hd⟩ := mem_defsOf.mp h
    rw [(hbd op hop).1] at hd; cases hd

/-- **`hhopJoin` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51n): see the header.  A register live at
`y` (resp. `n`) is live at the kid's target with the old kills (the regrouped stack kills less only at the kids'
targets and `G`'s, where `y` already killed it, or where the other kid's root has no register: `cross`), so
`JoinKid.alt` gives the alternatives there; a pending key's target is one of `Gs`'s, no entry after the join
(`goal`).  An entry of `Gs` after the join was one before (`goal`), reaches no kid's or `G`'s target (`low`), and
keeps its old alternatives.  ONE premise `JoinKid` (KIND: run fact; EXECUTED, `track-o51/n/m4.lean`, 263 of 263). -/
theorem dfGS_hopJoin [MapKeys Map] {Γ : Type} (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S)
    (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hp0 : b0.par = [])
    (hj0 : ∀ j ∈ getJmps b0.fin, NoA j) (hf0 : b0.fin = Termin.hop th0) (hp1 : b.par = [])
    (hj1 : ∀ j ∈ getJmps b.fin, NoA j) (hf1 : b.fin = Termin.hop th1) (s : GenSf Map) (y : Nat) (s1 : GenSf Map)
    (n : Nat) (s' : GenSf Map) (e0 : liftS (emit b0 : CM Map Nat) s = some (y, s1))
    (e1 : liftS (emit b : CM Map Nat) s1 = some (n, s'))
    (D : DFG ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s)
    (St : DFSide ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s)
    (H : JoinKid b0 b l0 l1 th0 th1 G R
      ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) Gs s) :
    DFG ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s' ∧
      DFSide ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s' := by
  obtain ⟨g1, e0', rfl⟩ := liftS_some e0
  obtain ⟨g2, e1', rfl⟩ := liftS_some e1
  obtain ⟨hyb, rfl⟩ := emit_eq e0' St.drop
  obtain ⟨hnb, rfl⟩ := emit_eq e1' St.drop
  subst hyb
  have hnb' : n = s.g.bo + 1 := hnb
  subst hnb'
  have hth0 : th0.args = [] := hj0 th0 (by rw [hf0]; exact List.mem_singleton_self _)
  have hth1 : th1.args = [] := hj1 th1 (by rw [hf1]; exact List.mem_singleton_self _)
  show DFG (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) ⟨{ s.g with bo := s.g.bo + 1 + 1, blocks := HoonMap.put (HoonMap.put s.g.blocks s.g.bo b0) (s.g.bo + 1) b }, s.soft⟩ ∧
    DFSide (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) ⟨{ s.g with bo := s.g.bo + 1 + 1, blocks := HoonMap.put (HoonMap.put s.g.blocks s.g.bo b0) (s.g.bo + 1) b }, s.soft⟩
  generalize hB2 : HoonMap.put (HoonMap.put s.g.blocks s.g.bo b0) (s.g.bo + 1) b = B2
  have hL : ∀ k bb, HoonMap.get s.g.blocks k = some bb → k < s.g.bo := St.lab
  have hJ : ∀ k bb (j : Jmp), HoonMap.get s.g.blocks k = some bb → j ∈ getJmps bb.fin → j.there < s.g.bo := St.jmp
  have ht0 : th0.there < s.g.bo := St.tgt _ (List.mem_cons_self ..) _ (List.mem_singleton_self _)
  have ht1 : th1.there < s.g.bo :=
    St.tgt _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ (List.mem_singleton_self _)
  -- the blocks
  have hy : HoonMap.get B2 s.g.bo = some b0 := by rw [← hB2, get_put_ne (by omega), get_put_self]
  have hn : HoonMap.get B2 (s.g.bo + 1) = some b := by rw [← hB2, get_put_self]
  have hlow : ∀ k, k < s.g.bo → HoonMap.get B2 k = HoonMap.get s.g.blocks k := fun k hk => by
    rw [← hB2, get_put_ne (by omega), get_put_ne (by omega)]
  have hblk : ∀ k bb, HoonMap.get B2 k = some bb → (k < s.g.bo ∧ HoonMap.get s.g.blocks k = some bb) ∨
      (k = s.g.bo ∧ bb = b0) ∨ (k = s.g.bo + 1 ∧ bb = b) := fun k bb hb => by
    rw [← hB2] at hb
    rcases get_put_cases hb with ⟨rfl, rfl⟩ | ⟨-, hb⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rcases get_put_cases hb with ⟨rfl, rfl⟩ | ⟨-, hb⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨hL k bb hb, hb⟩
  have hsub : ∀ k bb, HoonMap.get s.g.blocks k = some bb → HoonMap.get B2 k = some bb := fun k bb hb => by
    rw [hlow k (hL k bb hb)]; exact hb
  have hjn : ∀ k bb (j : Jmp), HoonMap.get B2 k = some bb → j ∈ getJmps bb.fin →
      (k < s.g.bo ∧ j.there < s.g.bo) ∨ (k = s.g.bo ∧ j = th0) ∨ (k = s.g.bo + 1 ∧ j = th1) := fun k bb j hb hj => by
    rcases hblk k bb hb with ⟨hk, hb'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hk, hJ k bb j hb' hj⟩
    · rw [hf0] at hj; exact Or.inr (Or.inl ⟨rfl, List.mem_singleton.mp hj⟩)
    · rw [hf1] at hj; exact Or.inr (Or.inr ⟨rfl, List.mem_singleton.mp hj⟩)
  have hrs : ∀ x z, RFrom s.g.blocks x z → RFrom B2 x z := fun x z h => rFrom_of_sub hsub h
  have hry : ∀ t, RFrom s.g.blocks th0.there t → RFrom B2 s.g.bo t := fun t h =>
    RFrom.step hy (by rw [hf0]; exact List.mem_singleton_self _) (hrs _ _ h)
  have hrn : ∀ t, RFrom s.g.blocks th1.there t → RFrom B2 (s.g.bo + 1) t := fun t h =>
    RFrom.step hn (by rw [hf1]; exact List.mem_singleton_self _) (hrs _ _ h)
  -- the trees
  have hQP : ∀ x q, q ∈ elsV (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) x → q ∈ elsV (joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs) x ∨ ((x = s.g.bo ∨ x = s.g.bo + 1) ∧
      (q ∈ flattenNeed l0.sure.ned ∨ q ∈ flattenNeed l1.sure.ned ∨ ∃ r ∈ R, q ∈ flattenNeed r.sure.ned)) :=
    fun x q h => by
      rcases mem_elsV_cons.mp h with ⟨p, hp, hx, hq⟩ | h
      · rw [mem_elEs_join] at hp
        rcases hp with (((rfl | rfl) | (rfl | hp) | rfl | hp) | ⟨r, hr, (rfl | rfl) | hp⟩)
        · simp [Lazy.sure, Sure.bunt, flattenNeed] at hq
        · simp [Lazy.sure, Sure.bunt, flattenNeed] at hq
        · exact Or.inr ⟨Or.inl hx.symm, Or.inl hq⟩
        · exact Or.inl (mem_elsV_cons.mpr (Or.inl ⟨p, (mem_elEs_kid _ _ _ _).mpr (Or.inr hp), hx, hq⟩))
        · exact Or.inr ⟨Or.inr hx.symm, Or.inr (Or.inl hq)⟩
        · exact Or.inl (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr
            (Or.inl ⟨p, (mem_elEs_kid _ _ _ _).mpr (Or.inr hp), hx, hq⟩))))
        · exact Or.inr ⟨Or.inl hx.symm, Or.inr (Or.inr ⟨r, hr, hq⟩)⟩
        · exact Or.inr ⟨Or.inr hx.symm, Or.inr (Or.inr ⟨r, hr, hq⟩)⟩
        · exact Or.inl (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr
            (Or.inl ⟨p, (mem_elEs_nn H.gnx _ _ _).mpr ⟨r, hr, Or.inr hp⟩, hx, hq⟩))))))
      · exact Or.inl (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr h))))))
  have hKPQ : ∀ x q, q ∈ elsV (joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs) x → q ∈ elsV (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) x ∨ (x = th0.there ∧ q ∈ flattenNeed l0.sure.ned) ∨
      (x = th1.there ∧ q ∈ flattenNeed l1.sure.ned) ∨ (x ∈ gTgts G ∧ ∃ r ∈ R, q ∈ flattenNeed r.sure.ned) :=
    fun x q h => by
      rcases mem_elsV_cons.mp h with ⟨p, hp, hx, hq⟩ | h
      · rcases (mem_elEs_kid _ _ _ _).mp hp with rfl | hp
        · exact Or.inr (Or.inl ⟨hx.symm, hq⟩)
        · exact Or.inl (mem_elsV_cons.mpr (Or.inl ⟨p, (mem_elEs_join _ _ _ _ _ _ _).mpr (by simp [hp]), hx, hq⟩))
      rcases mem_elsV_cons.mp h with ⟨p, hp, hx, hq⟩ | h
      · rcases (mem_elEs_kid _ _ _ _).mp hp with rfl | hp
        · exact Or.inr (Or.inr (Or.inl ⟨hx.symm, hq⟩))
        · exact Or.inl (mem_elsV_cons.mpr (Or.inl ⟨p, (mem_elEs_join _ _ _ _ _ _ _).mpr (by simp [hp]), hx, hq⟩))
      rcases mem_elsV_cons.mp h with ⟨p, hp, hx, hq⟩ | h
      · obtain ⟨r, hr, ⟨x', hx', rfl⟩ | hp⟩ := (mem_elEs_nn H.gnx _ _ _).mp hp
        · exact Or.inr (Or.inr (Or.inr ⟨hx ▸ hx', r, hr, hq⟩))
        · exact Or.inl (mem_elsV_cons.mpr (Or.inl ⟨p, (mem_elEs_join _ _ _ _ _ _ _).mpr (Or.inr ⟨r, hr, Or.inr hp⟩),
            hx, hq⟩))
      · exact Or.inl (mem_elsV_cons.mpr (Or.inr h))
  have hQy : ∀ q, q ∈ flattenNeed l0.sure.ned ∨ (∃ r ∈ R, q ∈ flattenNeed r.sure.ned) → q ∈ elsV (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) s.g.bo :=
    fun q h => by
      rcases h with h | ⟨r, hr, h⟩
      · exact mem_elsV_cons.mpr (Or.inl ⟨(s.g.bo, l0), (mem_elEs_join _ _ _ _ _ _ _).mpr (by simp), rfl, h⟩)
      · exact mem_elsV_cons.mpr (Or.inl ⟨(s.g.bo, r), (mem_elEs_join _ _ _ _ _ _ _).mpr (Or.inr ⟨r, hr, by simp⟩), rfl, h⟩)
  have hQn : ∀ q, q ∈ flattenNeed l1.sure.ned ∨ (∃ r ∈ R, q ∈ flattenNeed r.sure.ned) → q ∈ elsV (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) (s.g.bo + 1) :=
    fun q h => by
      rcases h with h | ⟨r, hr, h⟩
      · exact mem_elsV_cons.mpr (Or.inl ⟨(s.g.bo + 1, l1), (mem_elEs_join _ _ _ _ _ _ _).mpr (by simp), rfl, h⟩)
      · exact mem_elsV_cons.mpr (Or.inl ⟨(s.g.bo + 1, r), (mem_elEs_join _ _ _ _ _ _ _).mpr (Or.inr ⟨r, hr, by simp⟩),
          rfl, h⟩)
  have hroot : ∀ q, (q ∈ flattenNeed l0.sure.ned ∨ q ∈ flattenNeed l1.sure.ned ∨ ∃ r ∈ R, q ∈ flattenNeed r.sure.ned) →
      ∃ x, q ∈ elsV (joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs) x := fun q h => by
    rcases h with h | h | ⟨r, hr, h⟩
    · exact ⟨_, mem_elsV_cons.mpr (Or.inl ⟨(th0.there, l0), (mem_elEs_kid _ _ _ _).mpr (Or.inl rfl), rfl, h⟩)⟩
    · exact ⟨_, mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr
        (Or.inl ⟨(th1.there, l1), (mem_elEs_kid _ _ _ _).mpr (Or.inl rfl), rfl, h⟩)))⟩
    · cases hG : G with
      | next laz th => exact absurd hG (H.gnx laz th)
      | done => rw [H.done hG] at hr; cases hr
      | pick a c =>
        exact ⟨a.there, mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr (Or.inr (mem_elsV_cons.mpr
          (Or.inl ⟨(a.there, r), (mem_elEs_nn (G := CGoalL.pick a c) (fun _ _ h => by cases h) _ _ _).mpr
            ⟨r, hr, Or.inl ⟨a.there, by simp [gTgts], rfl⟩⟩, rfl, h⟩)))))⟩
  have hQsub : ∀ x q, q ∈ elsV (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) x → ∃ x', q ∈ elsV (joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs) x' := fun x q h => by
    rcases hQP x q h with h | ⟨-, h⟩
    · exact ⟨x, h⟩
    · exact hroot q h
  have hQlow : ∀ x q, x < s.g.bo → q ∈ elsV (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) x → q ∈ elsV (joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs) x := fun x q hx h => by
    rcases hQP x q h with h | ⟨hx', -⟩
    · exact h
    · omega
  -- definitions
  have hundef : ∀ w, Defd (mapVals (renBlob (unproxy s.g.cond)) B2) w → Defd (unpM s.g) w := fun w h => by
    obtain ⟨o, bb, hb, hm⟩ := defd_iff.mp h
    rw [get_mapVals] at hb
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [blockDefs_renBlob] at hm
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hm
    rcases hblk o b' hb' with ⟨-, hb''⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact defd_iff.mpr ⟨o, _, by rw [unpM, get_mapVals, hb'']; rfl,
        by rw [blockDefs_renBlob]; exact List.mem_map_of_mem hw'⟩
    · exact absurd hw' (quiet_defs hp0 H.bd0 w')
    · exact absurd hw' (quiet_defs hp1 H.bd1 w')
  have hhead : ∀ p c, HoonMap.get s.soft p = some c → ∃ bb, HoonMap.get s.g.blocks c.head = some bb :=
    fun p c hc => (St.head p c hc).imp fun _ h => h.1
  have hvo : ∀ x, s.g.bo ≤ x → vOpsL id ((softCalls s.soft).map Prod.snd) x = [] :=
    fun x hx => vOpsL_bo St.lab hhead hx
  have hq0 := quiet_hop hp0 H.bd0 hf0 hth0
  have hq1 := quiet_hop hp1 H.bd1 hf1 hth1
  have hmP : ∀ e ∈ Gs, e ∈ joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs := fun e he =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  have hk0 : ((CGoalL.next l0 th0, [], γ0) : GEl S Γ) ∈ joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs := List.mem_cons_self ..
  have hk1 : ((CGoalL.next l1 th1, [], γ1) : GEl S Γ) ∈ joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs :=
    List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hsr : ∀ o c x, HoonMap.get s.soft o = some c → (SoftReg B2 o c.last x ↔ SoftReg s.g.blocks o c.last x) :=
    fun o c x hc => softReg_sameAt (fun k hk => sameAt_of_get (hlow k hk)) hL hJ (St.soft o c hc).1
  have hsese : ∀ e ∈ joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs, ∀ t ∈ gTgts e.1, ∀ o c, HoonMap.get s.soft o = some c →
      SoftSese B2 t o c := fun e he t ht o c hc =>
    (D.sese e he t ht o c hc).grow (fun k hk => sameAt_of_get (hlow k hk)) hL hJ (St.soft o c hc).1
      fun k bb j hk hb hj => by
        rcases hjn k bb j hb hj with ⟨hk', -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · omega
        · exact (D.sese _ hk0 _ (List.mem_singleton_self _) o c hc).ent
        · exact (D.sese _ hk1 _ (List.mem_singleton_self _) o c hc).ent
  have hnewt : ∀ x o c, s.g.bo ≤ x → HoonMap.get s.soft o = some c →
      ¬ SoftReg B2 o c.last x ∧ x ≠ c.last ∧ x ≠ c.plain := fun x o c hx hc => by
    obtain ⟨h1, h2, h3⟩ := St.soft o c hc
    refine ⟨fun r => ?_, by omega, by omega⟩
    have := softReg_lt hJ h1 ((hsr o c x hc).mp r)
    omega
  -- the entries
  have hentPQ : ∀ t, GEntry B2 (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) t →
      GEntry s.g.blocks (joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs) t ∧ ¬ RFrom s.g.blocks th0.there t ∧
        ¬ RFrom s.g.blocks th1.there t := fun t h => by
    have n0 : ¬ RFrom s.g.blocks th0.there t := fun hr =>
      h _ (List.mem_cons_self ..) s.g.bo (by simp [gTgts, jmp0]) b0 th0 hy (by rw [hf0]; exact List.mem_singleton_self _)
        (hrs _ _ hr)
    have n1 : ¬ RFrom s.g.blocks th1.there t := fun hr =>
      h _ (List.mem_cons_self ..) (s.g.bo + 1) (by simp [gTgts, jmp0]) b th1 hn
        (by rw [hf1]; exact List.mem_singleton_self _) (hrs _ _ hr)
    refine ⟨fun e he t3 ht3 bb j hb hj hr => ?_, n0, n1⟩
    have hr' : RFrom s.g.blocks t3 t := RFrom.step hb hj hr
    rcases List.mem_cons.mp he with he0 | he
    · rw [he0] at ht3; rw [List.mem_singleton.mp ht3] at hr'; exact n0 hr'
    rcases List.mem_cons.mp he with he0 | he
    · rw [he0] at ht3; rw [List.mem_singleton.mp ht3] at hr'; exact n1 hr'
    rcases List.mem_cons.mp he with he0 | he
    · rw [he0] at ht3; rcases H.goal t3 ht3 with h0 | h0
      · exact n0 (h0.trans hr')
      · exact n1 (h0.trans hr')
    · exact h e (List.mem_cons_of_mem _ he) t3 ht3 bb j (hsub _ _ hb) hj (hrs _ _ hr)
  -- `DFSt`
  refine ⟨⟨⟨fun w hw => D.defLt w (hundef w hw), fun w hw => D.unp w (hw.imp id fun ⟨z, h⟩ => h.elim
      (fun h => let ⟨x', h'⟩ := hQsub z w h; ⟨x', Or.inl h'⟩) fun h => ⟨z, Or.inr h⟩), ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · -- into
    intro k bb j c hb hj hc
    change HoonMap.get (mapVals (renBlob (unproxy s.g.cond)) B2) k = some bb at hb
    rw [get_mapVals] at hb
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
    rcases hblk k b' hb' with ⟨-, hb''⟩ | ⟨-, hbe⟩ | ⟨-, hbe⟩
    · exact D.into k _ j c (by rw [unpM, get_mapVals, hb'']; rfl) hj hc
    · rw [hbe] at hj; have hj' : j ∈ (getJmps b0.fin).map (renJmp (unproxy s.g.cond)) := by rw [← getJmps_renFin]; exact hj
      rw [hf0] at hj'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj'
      rw [List.mem_singleton.mp ha] at hc
      change HoonMap.get s.soft th0.there = some c at hc
      rw [D.ent _ hk0 _ (List.mem_singleton_self _)] at hc; cases hc
    · rw [hbe] at hj; have hj' : j ∈ (getJmps b.fin).map (renJmp (unproxy s.g.cond)) := by rw [← getJmps_renFin]; exact hj
      rw [hf1] at hj'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj'
      rw [List.mem_singleton.mp ha] at hc
      change HoonMap.get s.soft th1.there = some c at hc
      rw [D.ent _ hk1 _ (List.mem_singleton_self _)] at hc; cases hc
  · -- ent
    intro e he t ht
    rcases List.mem_cons.mp he with rfl | he
    · have : s.g.bo ≤ t := by simp [gTgts, jmp0] at ht; omega
      cases hc : HoonMap.get s.soft t with
      | none => rfl
      | some c => exact absurd (St.soft t c hc).1 (by omega)
    · exact D.ent e (hmP e he) t ht
  · -- sese
    intro e he t ht o c hc
    rcases List.mem_cons.mp he with rfl | he
    · have : s.g.bo ≤ t := by simp [gTgts, jmp0] at ht; omega
      exact (hsese _ hk0 _ (List.mem_singleton_self _) o c hc).reent (hnewt t o c this hc)
    · exact hsese e (hmP e he) t ht o c hc
  · -- orph
    intro bl' hp' e he t ht hen z hl
    change Post (vOpsL id ((softCalls s.soft).map Prod.snd)) B2 bl' at hp'
    change GEntry B2 (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) t at hen
    change LiveK (mapVals (augBlob (keysTo s.g.cond)) bl')
      (fun x y => unproxy s.g.cond y ∈ elsV (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) x) t z at hl
    obtain ⟨bl, hp⟩ := post_exists (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks
    have hagree : ∀ k, k < s.g.bo → HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl') k =
        HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl) k := fun k hk => by
      rw [get_mapVals, get_mapVals, hp' k, hp k, hlow k hk]
    have hjA : ∀ k bb (j : Jmp), k < s.g.bo → HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl) k = some bb →
        j ∈ getJmps bb.fin → j.there < s.g.bo := fun k bb j hk hb hj => by
      have e := fin_augPost (ks := keysTo s.g.cond) hp k
      rw [hb] at e
      obtain ⟨b', hb', ef⟩ := Option.map_eq_some_iff.mp e.symm
      exact hJ k b' j hb' (by rw [ef]; exact hj)
    have hsubA : ∀ k bb, HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl) k = some bb →
        HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl') k = some bb := fun k bb hb => by
      have e := fin_augPost (ks := keysTo s.g.cond) hp k
      rw [hb] at e
      obtain ⟨b', hb', -⟩ := Option.map_eq_some_iff.mp e.symm
      rw [hagree k (hL k b' hb')]; exact hb
    have hrA : ∀ x w, RFrom (mapVals (augBlob (keysTo s.g.cond)) bl) x w → RFrom s.g.blocks x w :=
      fun x w h => rFrom_of_fin (fun k => (fin_augPost hp k).symm) h
    -- the alternatives of the old stack at `t0`, reached from `t`, give the new ones at `t`
    have hconv : ∀ t0, RFrom B2 t t0 →
        (OrphA (joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs) s.g s.soft z ∨ (unproxy s.g.cond z ≠ z ∧ ∃ e' ∈ Gs,
          ∃ t' ∈ gTgts e'.1, ¬ GEntry s.g.blocks (joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs) t' ∧ RFrom s.g.blocks t0 t' ∧
          LiveK (mapVals (augBlob (keysTo s.g.cond)) bl)
            (fun x y => unproxy s.g.cond y ∈ elsV (joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs) x) t' z)) →
        (unproxy s.g.cond z < s.g.re ∧ ¬ Defd (mapVals (renBlob (unproxy s.g.cond)) B2) (unproxy s.g.cond z) ∧
          ∀ x, unproxy s.g.cond z ∉ elsV (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) x ∧
            unproxy s.g.cond z ∉ softV s.soft x) ∨
        (unproxy s.g.cond z ≠ z ∧ ∃ e' ∈ joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs, ∃ t' ∈ gTgts e'.1,
          ¬ GEntry B2 (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) t' ∧ RFrom B2 t t' ∧
          LiveK (mapVals (augBlob (keysTo s.g.cond)) bl')
            (fun x y => unproxy s.g.cond y ∈ elsV (joinQ s.g.bo (s.g.bo + 1) l0 l1 R γ Gs) x) t' z) := by
      intro t0 hr0 h
      rcases h with ⟨h1, h2, h3⟩ | ⟨hne, e', he', t', ht', hn', hr', hl'⟩
      · refine Or.inl ⟨h1, fun hd => h2 (hundef _ hd), fun x => ⟨fun hm => ?_, (h3 x).2⟩⟩
        obtain ⟨x', hx'⟩ := hQsub x _ hm
        exact (h3 x').1 hx'
      · have ht'0 : t' < s.g.bo := St.tgt e' (hmP e' he') t' ht'
        refine Or.inr ⟨hne, e', List.mem_cons_of_mem _ he', t', ht', fun hq => hn' (hentPQ t' hq).1,
          hr0.trans (hrs _ _ hr'), liveK_of_sub hsubA (hl'.mono_on fun x hx hk => ?_)⟩
        have hx0 : x < s.g.bo := rfrom_lt (g := s.g) hJ (hrA _ _ hx) ht'0
        exact hQlow x _ hx0 hk
    rcases List.mem_cons.mp he with rfl | he
    · -- `y` or `n`
      have hyn : t = s.g.bo ∨ t = s.g.bo + 1 := by simpa [gTgts, jmp0] using ht
      rcases hyn with rfl | rfl
      · have hB : HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl') s.g.bo =
            some (augBlob (keysTo s.g.cond) (post [] b0)) := by
          rw [get_mapVals, hp' s.g.bo, ← hB2, get_put_ne (by omega), get_put_self, hvo _ (Nat.le_refl _)]; rfl
        cases hl with
        | here hb hr hk => rw [hB] at hb; cases hb; exact absurd (blockRF_of_aug hr) (hq0 z).1
        | @next _ _ j _ hb hj hl' hd hk =>
          rw [hB] at hb; cases hb
          have hj' : j = th0 := by simpa [augBlob, post, hf0, getJmps] using hj
          rw [hj'] at hl'
          have hl0 := liveK_of_below hagree hjA hl' ht0
          refine hconv th0.there (hry _ (RFrom.refl _)) (H.alt th0.there (Or.inl rfl) bl hp z
            (hl0.mono_on fun x hx hkp => ?_))
          rcases hKPQ x _ hkp with h | ⟨-, h⟩ | ⟨rfl, h⟩ | ⟨-, h⟩
          · exact h
          · exact absurd (hQy _ (Or.inl h)) hk
          · rw [H.cross1 (hrA _ _ hx)] at h; cases h
          · exact absurd (hQy _ (Or.inr h)) hk
      · have hB : HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl') (s.g.bo + 1) =
            some (augBlob (keysTo s.g.cond) (post [] b)) := by
          rw [get_mapVals, hp' (s.g.bo + 1), ← hB2, get_put_self, hvo _ (Nat.le_succ _)]; rfl
        cases hl with
        | here hb hr hk => rw [hB] at hb; cases hb; exact absurd (blockRF_of_aug hr) (hq1 z).1
        | @next _ _ j _ hb hj hl' hd hk =>
          rw [hB] at hb; cases hb
          have hj' : j = th1 := by simpa [augBlob, post, hf1, getJmps] using hj
          rw [hj'] at hl'
          have hl0 := liveK_of_below hagree hjA hl' ht1
          refine hconv th1.there (hrn _ (RFrom.refl _)) (H.alt th1.there (Or.inr rfl) bl hp z
            (hl0.mono_on fun x hx hkp => ?_))
          rcases hKPQ x _ hkp with h | ⟨rfl, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
          · exact h
          · rw [H.cross0 (hrA _ _ hx)] at h; cases h
          · exact absurd (hQn _ (Or.inl h)) hk
          · exact absurd (hQn _ (Or.inr h)) hk
    · -- an entry of `Gs`
      have ht0' : t < s.g.bo := St.tgt e (hmP e he) t ht
      obtain ⟨hPe, n0, n1⟩ := hentPQ t hen
      have hnot : ∀ x, RFrom s.g.blocks t x → x = th0.there ∨ x = th1.there ∨ x ∈ gTgts G → False :=
        fun x hx hc => by
          rcases H.low e he t ht x hx hc with h | h | ⟨e', he', t', ht', bb, j, hb, hj, hr⟩
          · exact n0 h
          · exact n1 h
          · exact hen e' (List.mem_cons_of_mem _ he') t' ht' bb j (hsub _ _ hb) hj (hrs _ _ hr)
      have hl0 := liveK_of_below hagree hjA hl ht0'
      have hlP : LiveK (mapVals (augBlob (keysTo s.g.cond)) bl)
          (fun x y => unproxy s.g.cond y ∈ elsV (joinP l0 l1 th0 th1 G R γ0 γ1 γ Gs) x) t z :=
        hl0.mono_on fun x hx hkp => by
          rcases hKPQ x _ hkp with h | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hg, -⟩
          · exact h
          · exact (hnot _ (hrA _ _ hx) (Or.inl rfl)).elim
          · exact (hnot _ (hrA _ _ hx) (Or.inr (Or.inl rfl))).elim
          · exact (hnot _ (hrA _ _ hx) (Or.inr (Or.inr hg))).elim
      rcases D.orph bl hp e (hmP e he) t ht hPe z hlP with h1 | ⟨hne, e2, he2, t2, ht2, hn2, hr2, hl2⟩
      · exact hconv t (RFrom.refl _) (Or.inl h1)
      · refine hconv t (RFrom.refl _) (Or.inr ⟨hne, e2, ?_, t2, ht2, hn2, hr2, hl2⟩)
        rcases List.mem_cons.mp he2 with he0 | he2
        · rw [he0] at ht2; exact (hnot _ hr2 (Or.inl (List.mem_singleton.mp ht2))).elim
        rcases List.mem_cons.mp he2 with he0 | he2
        · rw [he0] at ht2; exact (hnot _ hr2 (Or.inr (Or.inl (List.mem_singleton.mp ht2)))).elim
        rcases List.mem_cons.mp he2 with he0 | he2
        · rw [he0] at ht2; exact (hnot _ hr2 (Or.inr (Or.inr ht2))).elim
        · exact he2
  · -- `DFSide`
    refine ⟨St.drop, fun k bb hb => ?_, fun k bb j hb hj => ?_, fun e he t ht => ?_, fun z q hq => ?_,
      fun z q hz => ?_, fun o c hc => ?_, fun x bb z hb hz => ?_, St.cond, fun o c hc => ?_⟩
    · show k < s.g.bo + 1 + 1
      rcases hblk k bb hb with ⟨h, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    · show j.there < s.g.bo + 1 + 1
      rcases hjn k bb j hb hj with ⟨-, h⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega
    · show t < s.g.bo + 1 + 1
      rcases List.mem_cons.mp he with he0 | he
      · rw [he0] at ht; simp [gTgts, jmp0] at ht; omega
      · have := St.tgt e (hmP e he) t ht; omega
    · rcases hq with hq | hq
      · exact St.vlt z q (Or.inl hq)
      · obtain ⟨x', hx'⟩ := hQsub z q hq
        exact St.vlt x' q (Or.inr hx')
    · have hz' : s.g.bo + 1 + 1 ≤ z := hz
      refine ⟨(St.vbo z q (by omega)).1, fun hm => ?_⟩
      rcases hQP z q hm with h | ⟨h, -⟩
      · exact (St.vbo z q (by omega)).2 h
      · omega
    · obtain ⟨h1, h2, h3⟩ := St.soft o c hc
      show o < s.g.bo + 1 + 1 ∧ c.last < s.g.bo + 1 + 1 ∧ c.plain < s.g.bo + 1 + 1
      exact ⟨by omega, by omega, by omega⟩
    · rcases hblk x bb hb with ⟨hx, hb'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact St.ment x bb z hb' hz
      · rw [hvo _ (Nat.le_refl _)] at hz
        exact hz.elim (fun h => absurd h (hq0 z).1) fun h => absurd h (hq0 z).2
      · rw [hvo _ (Nat.le_succ _)] at hz
        exact hz.elim (fun h => absurd h (hq1 z).1) fun h => absurd h (hq1 z).2
    · obtain ⟨bb, hb, hf⟩ := St.head o c hc
      exact ⟨bb, hsub _ _ hb, hf⟩

#check @dfGS_hopJoin

end Raw
end SkaModel
end Formalization
