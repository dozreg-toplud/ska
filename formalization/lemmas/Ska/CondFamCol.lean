import lemmas.Ska.CondFamMono

/-!
# `CondFam` through `+collapse-lazy-atom` and the block that takes its atom (track CU9)

The calculus' composite fields `colForl` and `colInc` (`ColForlAt`, `ColIncAt`, at the switch `Cs = true`) at the
family `CondFam`, where the soft map is empty (the unary run):

* `colGate_spec`, `colWalk_spec`, `collapseL_open`: what `+collapse-lazy-atom` does to the state, on `CM`: ops in
  front of the walked blocks (and one new bomb block), which define every register of the tree's entries but the atom
  register `r` (the cover) and define only those and fresh ones; every `cond` entry it changes is a proxy of `r`
  (`ProxyFor`).
* `condFam_colStep`: the family after such a walk and new blocks, one of which defines `r`, from the family at a
  stack whose top tree has no root register: a register of the top tree's entries is defined at its label after, or
  is `r`; a rider's root moves to the new target; an orphan stays one or is `r`.
* `condFam_colForlE`, `condFam_colIncE`: the two fields at the empty soft map.  The root registers of the goal's tree
  are dropped first (`CondFam.dropSub`: orphans, from the stack tie at the floor `keyDK`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-! ## `+collapse-lazy-atom` on `CM` -/

/-- **The source of `+collapse-gate`'s ops** (track CU9): `r` itself, or a fresh proxy of `r`. -/
theorem colSrc_spec {r o oL src : Nat} {g g' : Comp.Gen Map} (hd : g.drop = false)
    (h : (if oL = o then pure r else proxy r oL : CM Map Nat) g = some (src, g')) :
    ProxyFor r g g' ∧ g'.blocks = g.blocks ∧ g'.drop = false ∧ g'.bo = g.bo ∧ g.re ≤ g'.re ∧
      (src = r ∨ g.re ≤ src) := by
  obtain ⟨PF, hb, hd', hbo, hre, -⟩ := collSrc_spec h hd
  refine ⟨PF, hb, hd'.trans hd, hbo, hre, ?_⟩
  split at h
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl h.1.symm
  · unfold proxy at h
    dsimp only at h
    simp only [hd, Bool.false_eq_true, if_false] at h
    obtain ⟨tag, -, e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    exact Or.inr (Nat.le_of_eq e.1)

/-- The source, then ops in front of the node's block. -/
theorem colOps_spec {r o x : Nat} {F : Nat → List Pole} {g g' : Comp.Gen Map} (hd : g.drop = false)
    (h : ((if x = o then pure r else proxy r x : CM Map Nat) >>= fun src => addOps x (F src)) g = some ((), g')) :
    ∃ src, (src = r ∨ g.re ≤ src) ∧ Prep (fun k => if k = x then F src else []) g.blocks g'.blocks ∧ g'.bo = g.bo ∧
      g'.drop = false ∧ g.re ≤ g'.re ∧ ProxyFor r g g' := by
  obtain ⟨src, g2, h3, h4⟩ := bind_some h
  obtain ⟨PF, hb, hd2, hbo, hre, hsrc⟩ := colSrc_spec hd h3
  obtain ⟨⟨a1, a2, -, a4, -, -⟩, hc, hP⟩ := addOps_step hd2 h4
  exact ⟨src, hsrc, by rw [← hb]; exact hP, a1.trans hbo, a2.trans hd2, Nat.le_trans hre a4,
    PF.trans (ProxyFor.of_eq a4 hc)⟩

/-- **`+collapse-gate` at a node** (track CU9; on `CM`): ops `A` in front of the node's block; `cond` grows by proxies
of `r` only; the ops define every register of the node's need but `r` and the fresh ones (the cover), and only
registers of the need or fresh ones. -/
theorem colGate_spec {r o x : Nat} {s : Sure S} {g g' : Comp.Gen Map} (hd : g.drop = false)
    (h : collapseGate r o x s g = some ((), g')) :
    ∃ A, Prep (fun k => if k = x then A else []) g.blocks g'.blocks ∧ g'.bo = g.bo ∧ g'.drop = false ∧ g.re ≤ g'.re ∧
      ProxyFor r g g' ∧ (∀ y, NMem s.ned y → y = r ∨ g.re ≤ y ∨ y ∈ defsOf A) ∧
      ∀ y ∈ defsOf A, NMem s.ned y ∨ g.re ≤ y := by
  unfold collapseGate at h
  obtain ⟨ned, g1, h1, h2⟩ := bind_some h
  have L := sureRequireLook_spec h1
  obtain ⟨k, rfl⟩ := L.gen
  have hgk : g.re ≤ k := L.le
  have hd1 : ({ g with re := k } : Comp.Gen Map).drop = false := hd
  have pf1 : ProxyFor r g ({ g with re := k } : Comp.Gen Map) := ProxyFor.of_eq hgk rfl
  have hmem : ∀ y, NMem ned y → NMem s.ned y ∨ g.re ≤ y := fun y hy => (L.mem y hy).imp_right fun h => h.1
  have ops : ∀ F : Nat → List Pole,
      ((if x = o then pure r else proxy r x : CM Map Nat) >>= fun src => addOps x (F src))
        ({ g with re := k } : Comp.Gen Map) = some ((), g') →
      (∀ src, (∀ y, NMem s.ned y → y = src ∨ y ∈ defsOf (F src)) ∧ ∀ y ∈ defsOf (F src), NMem ned y) →
      ∃ A, Prep (fun k => if k = x then A else []) g.blocks g'.blocks ∧ g'.bo = g.bo ∧ g'.drop = false ∧
        g.re ≤ g'.re ∧ ProxyFor r g g' ∧ (∀ y, NMem s.ned y → y = r ∨ g.re ≤ y ∨ y ∈ defsOf A) ∧
        ∀ y ∈ defsOf A, NMem s.ned y ∨ g.re ≤ y := by
    intro F h3 hF
    obtain ⟨src, hsrc, hP, hbo, hdr, hre, PF⟩ := colOps_spec hd1 h3
    refine ⟨F src, hP, hbo, hdr, Nat.le_trans hgk hre, pf1.trans PF, fun y hy => ?_,
      fun y hy => hmem y ((hF src).2 y hy)⟩
    rcases (hF src).1 y hy with e | e
    · rcases hsrc with e' | e'
      · exact Or.inl (e.trans e')
      · exact Or.inr (Or.inl (by rw [e]; exact Nat.le_trans hgk e'))
    · exact Or.inr (Or.inr e)
  have skip : (∀ y, NMem s.ned y → y = r) →
      ∃ A, Prep (fun k' => if k' = x then A else []) g.blocks ({ g with re := k } : Comp.Gen Map).blocks ∧
        ({ g with re := k } : Comp.Gen Map).bo = g.bo ∧ ({ g with re := k } : Comp.Gen Map).drop = false ∧
        g.re ≤ ({ g with re := k } : Comp.Gen Map).re ∧ ProxyFor r g ({ g with re := k } : Comp.Gen Map) ∧
        (∀ y, NMem s.ned y → y = r ∨ g.re ≤ y ∨ y ∈ defsOf A) ∧ ∀ y ∈ defsOf A, NMem s.ned y ∨ g.re ≤ y :=
    fun hr => ⟨[], prep_same, rfl, hd, hgk, pf1, fun y hy => Or.inl (hr y hy), fun y hy => by simp [defsOf] at hy⟩
  have crash : ∀ ned' : Need, (∀ y, NMem s.ned y → NMem ned' y) → ∀ src : Nat,
      (∀ y, NMem s.ned y → y = src ∨
        y ∈ defsOf (Pole.cel src :: ((flattenNeed ned').filter (· != src)).map fun x => Pole.imm (A 0) x)) ∧
      ∀ y ∈ defsOf (Pole.cel src :: ((flattenNeed ned').filter (· != src)).map fun x => Pole.imm (A 0) x),
        NMem ned' y := by
    intro ned' hk src
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · by_cases e : y = src
      · exact Or.inl e
      · refine Or.inr ?_
        simp only [defsOf_cons, aliasDst, Option.toList_none, List.nil_append, defsOf_fill]
        exact List.mem_filter.mpr ⟨(mem_flatten ned' y).mpr (hk y hy), by simp [e]⟩
    · simp only [defsOf_cons, aliasDst, Option.toList_none, List.nil_append, defsOf_fill] at hy
      exact (mem_flatten ned' y).mp (List.mem_filter.mp hy).1
  cases ned with
  | none =>
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq, true_and] at h2
    subst h2
    exact skip fun y hy => (L.old y hy).elim
  | this r' =>
    dsimp only at h2
    split at h2
    · rename_i e
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq, true_and] at h2
      subst h2
      exact skip fun y hy => (show y = r' from L.old y hy).trans e.symm
    · refine ops (fun src => [Pole.mov src r']) h2 fun src => ⟨fun y hy => Or.inr ?_, fun y hy => ?_⟩
      · have e : y = r' := L.old y hy
        subst e; simp [defsOf, aliasDst]
      · simp only [defsOf, List.filterMap_cons, aliasDst, List.filterMap_nil, List.mem_singleton] at hy
        exact hy
  | pair p q => exact ops _ h2 (crash _ fun y hy => L.old y hy)
  | both r0 p q => exact ops _ h2 (crash _ fun y hy => L.old y hy)

/-- **The walk of `+collapse-lazy-atom`** (track CU9; on `CM`): ops in front of the walked blocks; `cond` grows by
proxies of `r` only; every register of a walked node is `r`, fresh, or defined by the ops at its label (the cover);
a register defined after is defined before, fresh, or a walked node's. -/
theorem colWalk_spec {r o : Nat} {l : Lazy S} {g g1 : Comp.Gen Map} (hd : g.drop = false)
    (h : walkLazy (collapseGate r o) o l g = some ((), g1)) :
    ∃ P, Prep P g.blocks g1.blocks ∧ g1.bo = g.bo ∧ g1.drop = false ∧ g.re ≤ g1.re ∧ ProxyFor r g g1 ∧
      (∀ e ∈ (o, l) :: entries l, ∀ y, NMem e.2.sure.ned y → y = r ∨ g.re ≤ y ∨ y ∈ defsOf (P e.1)) ∧
      ∀ y, Defd g1.blocks y → Defd g.blocks y ∨ g.re ≤ y ∨ ∃ e ∈ (o, l) :: entries l, NMem e.2.sure.ned y := by
  obtain ⟨⟨hbo, hdr, hre, PF⟩, P, hP, hcov, -, -⟩ := walkLazy_prepD
    (St := fun a b : Comp.Gen Map => b.bo = a.bo ∧ (a.drop = false → b.drop = false) ∧ a.re ≤ b.re ∧ ProxyFor r a b)
    (R := fun _ _ => True) (D := fun y => y = r ∨ g.re ≤ y)
    (fun a => ⟨rfl, id, Nat.le_refl _, ProxyFor.refl r a⟩)
    (fun a b c h1 h2 => ⟨h2.1.trans h1.1, fun h => h2.2.1 (h1.2.1 h), Nat.le_trans h1.2.2.1 h2.2.2.1,
      h1.2.2.2.trans h2.2.2.2⟩)
    (fun _ _ _ _ _ => trivial)
    (fun x s a b h0 h => by
      obtain ⟨A, hP, hbo, hdr, hre, PF, hcov, -⟩ := colGate_spec (h0.2.1 hd) h
      exact ⟨⟨hbo, fun _ => hdr, hre, PF⟩, A, hP, fun y hy => (hcov y hy).elim (fun e => Or.inl (Or.inl e))
        (fun e => e.elim (fun e => Or.inl (Or.inr (Nat.le_trans h0.2.2.1 e))) Or.inr), fun _ _ => trivial⟩) h
  have W := walkLazy_inv (W := fun a : Comp.Gen Map => a.drop = false ∧ g.re ≤ a.re ∧
      ∀ y, Defd a.blocks y → Defd g.blocks y ∨ g.re ≤ y ∨ ∃ e ∈ (o, l) :: entries l, NMem e.2.sure.ned y)
    (fun e he a b ha h => by
      obtain ⟨A, hP, hbo, hdr, hre, PF, -, hwr⟩ := colGate_spec ha.1 h
      refine ⟨hdr, Nat.le_trans ha.2.1 hre, fun y hy => ?_⟩
      obtain ⟨k, b0, hb0, hm⟩ := (defd_prep hP).mp hy
      rcases hm with hm | hm
      · exact ha.2.2 y (defd_iff.mpr ⟨k, b0, hb0, hm⟩)
      · split at hm
        · rcases hwr y hm with h1 | h1
          · exact Or.inr (Or.inr ⟨e, he, h1⟩)
          · exact Or.inr (Or.inl (Nat.le_trans ha.2.1 h1))
        · simp [defsOf] at hm)
    ⟨hd, Nat.le_refl _, fun y hy => Or.inl hy⟩ h
  exact ⟨P, hP, hbo, hdr hd, hre, PF, fun e he y hy => (hcov e he y hy).elim (fun h => h.elim Or.inl fun h => Or.inr (Or.inl h))
    fun h => Or.inr (Or.inr h), W.2.2⟩

/-- **`+collapse-lazy-atom` that answers the register `r`** (track CU9; on `CM`): the old blocks get ops in front
(`P`; a new bomb block may be emitted at the old `bo`); `cond` grows by proxies of `r` only; every register of an
entry of the goal's tree is `r`, fresh, or defined by the ops at the entry's label (the cover; the root's registers
are not: they are the atom register, or dropped at the bomb block); a register defined after is defined before,
fresh, `r`, or an entry's. -/
theorem collapseL_open {laz : Lazy S} {th : Jmp} {g g1 : Comp.Gen Map} {r o : Nat} (hd : g.drop = false)
    (hfree : HoonMap.get g.blocks g.bo = Option.none)
    (h : collapseLazyAtomL ⟨laz, th⟩ g = some (some (r, o), g1)) :
    ∃ P : Nat → List Pole, g.bo ≤ g1.bo ∧ g.re ≤ g1.re ∧ g1.drop = false ∧
      (∀ k, k < g.bo → HoonMap.get g1.blocks k = (HoonMap.get g.blocks k).map (pre (P k))) ∧
      ProxyFor r g g1 ∧
      (∀ e ∈ entries laz, ∀ y, NMem e.2.sure.ned y → y = r ∨ g.re ≤ y ∨ y ∈ defsOf (P e.1)) ∧
      ∀ y, Defd g1.blocks y → Defd g.blocks y ∨ g.re ≤ y ∨ y = r ∨ ∃ e ∈ entries laz, NMem e.2.sure.ned y := by
  unfold collapseLazyAtomL at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
  obtain ⟨nedS, ga, h1, h⟩ := bind_some h
  have L := sureRequireLook_spec h1
  obtain ⟨k1, rfl⟩ := L.gen
  have L1 : g.re ≤ k1 := L.le
  have hd0 : ({ g with re := k1 } : Comp.Gen Map).drop = false := hd
  obtain ⟨⟨r', o'⟩, gh, hh, h⟩ := bind_some h
  have hh' : collapseHead nedS th.there ({ g with re := k1 } : Comp.Gen Map) = some ((r', o'), gh) := by
    cases nedS <;> exact hh
  obtain ⟨-, hre, hcase⟩ := collapseHead_spec hd0 hh'
  have hre' : g.re ≤ gh.re := Nat.le_trans L1 hre
  have hgc : gh.cond = g.cond := by rcases hcase with ⟨-, k, rfl⟩ | ⟨-, k, rfl⟩ <;> rfl
  have hdh : gh.drop = false := by rcases hcase with ⟨-, k, rfl⟩ | ⟨-, k, rfl⟩ <;> exact hd
  have hbh : g.bo ≤ gh.bo := by
    rcases hcase with ⟨-, k, rfl⟩ | ⟨-, k, rfl⟩
    · exact Nat.le_refl _
    · exact Nat.le_succ _
  have hgb : ∀ k, k < g.bo → HoonMap.get gh.blocks k = HoonMap.get g.blocks k := fun k hk => by
    rcases hcase with ⟨-, k', rfl⟩ | ⟨-, k', rfl⟩
    · rfl
    · show HoonMap.get (HoonMap.put g.blocks g.bo _) k = _
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]
  have hgd : ∀ y, Defd gh.blocks y → Defd g.blocks y := fun y hy => by
    rcases hcase with ⟨-, k', rfl⟩ | ⟨-, k', rfl⟩
    · exact hy
    · rcases (defd_put (b := (⟨[], [], Termin.bom Option.none⟩ : Blob)) hfree).mp hy with h | h
      · exact h
      · simp [blockDefs] at h
  obtain ⟨gq, gc, hc, h⟩ := bind_some h
  simp only [get_apply, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  split at h
  · rename_i hdd; exact absurd hdd (by simp [hdh])
  obtain ⟨u, gw, hw, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  obtain ⟨P, hP, hbo, hdr, hre2, PF, hcov, hdef⟩ := colWalk_spec hdh hw
  rw [entries_mk] at hcov hdef
  refine ⟨P, by rw [hbo]; exact hbh, Nat.le_trans hre' hre2, hdr, fun k hk => by rw [hP k, hgb k hk],
    (ProxyFor.of_eq hre' hgc).trans PF, fun e he y hy => ?_, fun y hy => ?_⟩
  · rcases hcov e (List.mem_cons_of_mem _ he) y hy with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Nat.le_trans hre' h))
    · exact Or.inr (Or.inr h)
  · rcases hdef y hy with h | h | ⟨e, he, h⟩
    · exact Or.inl (hgd y h)
    · exact Or.inr (Or.inl (Nat.le_trans hre' h))
    · rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨e, he, h⟩))

/-! ## The family through the walk and the defining block -/

section Col
variable {g0 : Comp.Gen Map} {rid : Nat} {laz0 : Lazy S}

/-- **`CondFam` after a walk that covers the top tree's entries but one register `r`, then new blocks one of which
defines `r`** (track CU9; the step of `+collapse-lazy-atom` with `+forl`'s join or `%4`'s increment block).  The
top's tree `laz1` has no root register; the walk (to `g1`) puts ops in front of old blocks which define every register
of an entry of `laz1` but `r` (`hcov`), every `cond` entry it changes names `r` (`hcond`), and a register it defines is
defined before, `r`, or an entry's (`hdef1`); then new blocks only (to `g'`): `r` is defined at the new label `od`, the
new top is a goal at the new label `oc` whose tree and new riders have roots only.  A register of an entry of `laz1` is
defined at its label after or is `r`; a rider's root moves to `oc`; an orphan stays one, is `r`, or is a root of the new
top at `oc`. -/
theorem condFam_colStep {laz1 : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : List Nat} {Gs : List (GEl S (List Nat))}
    {s : GenSf Map} {g1 g' : Comp.Gen Map} {r oc od : Nat} {sur' : Sure S} {Rs : List (Sure S)} {P : Nat → List Pole}
    (hc : CondFam g0 rid laz0 ((CGoalL.next laz1 th, R, γ) :: Gs) s)
    (hroot : flattenNeed laz1.sure.ned = [])
    (hbo1 : s.g.bo ≤ g1.bo) (hre1 : s.g.re ≤ g1.re)
    (hblk1 : ∀ k, k < s.g.bo → HoonMap.get g1.blocks k = (HoonMap.get s.g.blocks k).map (pre (P k)))
    (hcov : ∀ e ∈ entries laz1, ∀ y, NMem e.2.sure.ned y → y = r ∨ y ∈ defsOf (P e.1))
    (hcond : ∀ k, HoonMap.get g1.cond k ≠ HoonMap.get s.g.cond k → ∃ tag, HoonMap.get g1.cond k = some (r, tag))
    (hdef1 : ∀ y, y < s.g.re → Defd g1.blocks y →
      Defd s.g.blocks y ∨ y = r ∨ ∃ e ∈ entries laz1, NMem e.2.sure.ned y)
    (hrg : RG g') (hjf : JFit g' (jmp0 oc)) (hbo2 : g1.bo ≤ g'.bo) (hre2 : g1.re ≤ g'.re)
    (hblk2 : ∀ k, k < g1.bo → HoonMap.get g'.blocks k = HoonMap.get g1.blocks k) (hcd2 : g'.cond = g1.cond)
    (hoc : g1.bo ≤ oc) (hocb : ∃ b, HoonMap.get g'.blocks oc = some b)
    (hod : g1.bo ≤ od) (hdef : ∃ i, DefSite g'.blocks r (od, i))
    (hdef2 : ∀ y, y < g1.re → Defd g'.blocks y → Defd g1.blocks y ∨ y = r) :
    CondFam g0 rid laz0 ((CGoalL.next (ofSure sur') (jmp0 oc), Rs.map ofSure ++ R, γ) :: Gs) ⟨g', s.soft⟩ := by
  have hbo : s.g.bo ≤ g'.bo := Nat.le_trans hbo1 hbo2
  have hre : s.g.re ≤ g'.re := Nat.le_trans hre1 hre2
  have hblk : ∀ k, k < s.g.bo → HoonMap.get g'.blocks k = (HoonMap.get s.g.blocks k).map (pre (P k)) := fun k hk => by
    rw [hblk2 k (Nat.lt_of_lt_of_le hk hbo1), hblk1 k hk]
  have hs : ∀ k, k < s.g.bo → SameAt k s.g.blocks g'.blocks := fun k hk =>
    ⟨fun b hb => ⟨pre (P k) b, by rw [hblk k hk, hb]; rfl, rfl, rfl⟩, fun hn => by rw [hblk k hk, hn]; rfl⟩
  obtain ⟨i, hdef⟩ := hdef
  have hdb : ∃ b, HoonMap.get g'.blocks od = some b := let ⟨b, hb, _⟩ := defSite_mem hdef; ⟨b, hb⟩
  have newR : NewWhy s.g g' ((CGoalL.next (ofSure sur') (jmp0 oc), Rs.map ofSure ++ R, γ) :: Gs) r :=
    ⟨od, Nat.le_trans hbo1 hod, hdb, Or.inl ⟨i, hdef⟩⟩
  refine ⟨hrg, fun x hx j hjx => ?_, Nat.le_trans hc.bo hbo, Nat.le_trans hc.re hre, hc.lz,
    hc.pkS hs (fun e he t ht => Or.inl (pickTs_top (by pick_top) e he t ht)), fun _ k df tag h1 h2 h3 => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · rw [List.mem_singleton.mp hjx]; exact hjf
    · exact jfit_sameAt (hc.jf x (List.mem_cons_of_mem _ hx) j hjx) hbo hs
  have h1' : HoonMap.get g1.cond k = some (df, tag) := by rw [← hcd2]; exact h1
  by_cases hold : HoonMap.get s.g.cond k = some (df, tag)
  case neg =>
    obtain ⟨tag', ht⟩ := hcond k (fun e => hold (e ▸ h1'))
    have hdr : df = r := by rw [h1'] at ht; cases ht; rfl
    subst hdr
    exact Or.inl ⟨od, Nat.le_trans hc.bo (Nat.le_trans hbo1 hod), hdb,
      noReach_step hc.lz hc.bo hc.rg.jb hs (Or.inl (Nat.le_trans hbo1 hod)), Or.inl ⟨i, hdef⟩⟩
  refine (hc.why hc.rg.drop k df tag hold h2 h3).step (s' := ⟨g', s.soft⟩) hc.lz hc.bo hc.rg.lab hc.rg.jb hs
    (fun o ho h => ?_) (fun o ho hb h => ?_) (fun _ hor => ?_)
  · obtain ⟨j, hj⟩ := h
    obtain ⟨b, hb, -⟩ := defSite_mem hj
    exact defAt_keep hb (show HoonMap.get g'.blocks o = some (pre (P o) b) by rw [hblk o ho, hb]; rfl) rfl
      ⟨P o, rfl⟩ ⟨j, hj⟩
  · rcases mem_elsV_cons.mp h with hw | h
    · obtain ⟨l, hl, hw'⟩ := tw_elEs_next.mp hw
      rcases List.mem_cons.mp hl with rfl | hl
      · -- the top tree: no root register; an entry's register is `r` or defined at its label
        rcases tw_treeEs.mp hw' with ⟨-, hq⟩ | ⟨e, he, heo, hm⟩
        · rw [hroot] at hq; cases hq
        · rcases hcov e he df ((mem_flatten _ _).mp hm) with hdr | hdf
          · subst hdr; exact Or.inr (Or.inr newR)
          · obtain ⟨b', hb'⟩ := hb
            have hb2 : HoonMap.get g'.blocks o = some b' := hb'
            rw [hblk o ho] at hb2
            obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb2
            have hm' : df ∈ blockDefs (pre (P o) b0) := mem_blockDefs.mpr (Or.inr (by
              rw [show (pre (P o) b0).body = P o ++ b0.body from rfl, defsOf_append]
              exact List.mem_append_left _ (heo ▸ hdf)))
            obtain ⟨⟨o', i'⟩, hs1, hs2⟩ := defSite_of_mem hb' hm'
            cases hs1
            exact Or.inl ⟨i', hs2⟩
      · -- a rider: its root moves to the new target, its entries stay
        have hl' : l ∈ ofSure sur' :: (Rs.map ofSure ++ R) := List.mem_cons_of_mem _ (List.mem_append_right _ hl)
        rcases tw_treeEs_move (t' := oc) hw' with hk | hk
        · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨l, hl', hk⟩))))
        · exact Or.inr (Or.inr ⟨oc, Nat.le_trans hbo1 hoc, hocb,
            Or.inr (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨l, hl', hk⟩)))⟩)
    · exact Or.inr (Or.inl (mem_elsV_cons.mpr (Or.inr h)))
  · -- an orphan: `r` (defined at the new label), a root of the new top (at the new target), or an orphan still
    by_cases hdr : df = r
    · subst hdr; exact Or.inr newR
    obtain ⟨hlt, hnd, hx⟩ := hor
    by_cases hin : ∃ z, df ∈ elsV ((CGoalL.next (ofSure sur') (jmp0 oc), Rs.map ofSure ++ R, γ) :: Gs) z
    · obtain ⟨z, hz⟩ := hin
      rcases mem_elsV_cons.mp hz with hw | hz'
      · obtain ⟨l, hl, hw'⟩ := tw_elEs_next.mp hw
        rcases tw_treeEs.mp hw' with ⟨hzo, hq⟩ | hen
        · have hzo' : z = oc := hzo
          subst hzo'
          exact Or.inr ⟨z, Nat.le_trans hbo1 hoc, hocb, Or.inr hz⟩
        · rcases List.mem_cons.mp hl with rfl | hl
          · rw [entries_ofSure] at hen; exact absurd hen tw_nil
          · rcases List.mem_append.mp hl with hl | hl
            · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hl
              rw [entries_ofSure] at hen; exact absurd hen tw_nil
            · exact absurd (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr
                ⟨l, List.mem_cons_of_mem _ hl, tw_treeEs.mpr (Or.inr hen)⟩))) (hx z).1
      · exact absurd (mem_elsV_cons.mpr (Or.inr hz')) (hx z).1
    · refine Or.inl ⟨Nat.lt_of_lt_of_le hlt hre, fun hD => ?_, fun x => ⟨fun hm => hin ⟨x, hm⟩, (hx x).2⟩⟩
      rcases hdef2 df (Nat.lt_of_lt_of_le hlt hre1) hD with hD1 | h
      · rcases hdef1 df hlt hD1 with h | h | ⟨e, he, h⟩
        · exact hnd h
        · exact hdr h
        · exact (hx e.1).1 (mem_elsV_cons.mpr (Or.inl (tw_elEs_next.mpr ⟨laz1, List.mem_cons_self ..,
            tw_treeEs.mpr (Or.inr ⟨e, he, rfl, (mem_flatten _ _).mpr h⟩)⟩)))
      · exact hdr h

/-- **The family and the state after `+collapse-lazy-atom` answered `r`, where the soft map is empty** (track CU9):
from the stack tie at the floor `keyDK` and the potential of the goal's tree, the family at the collapse's start holds
at the tree without its root's registers (they are orphans, `CondFam.dropSub`: the potential counts each once); the
collapse is `collapseL_open`'s walk (the entries' registers are below `re`, so none is fresh); `RG` and the fit of the
answered label hold after (`hr_collapseLazyAtomL`). -/
theorem condFam_colPre {D : Comp.Gen Map → Nat → Nat} {r o : Nat} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)}
    {γ : List Nat} {Gs : List (GEl S (List Nat))} {ri X : List Nat}
    (hT : TieD (some (keyDK fun _ => false)) true R Gs D) {s0 s1 : GenSf Map}
    (hc : CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs) s0) (hs : ¬ SoftNE s0)
    (gx : GXD D s0.g (X ++ (sarR laz ++ ri)))
    (e0 : collapseLazyAtomLS ⟨laz, th⟩ s0 = some (some (r, o), s1)) :
    ∃ P : Nat → List Pole, s1.soft = s0.soft ∧
      CondFam g0 rid laz0 ((CGoalL.next (mk Sure.bunt laz.fork laz.bond) th, R, γ) :: Gs) s0 ∧
      RG s1.g ∧ JFit s1.g (jmp0 o) ∧ s0.g.bo ≤ s1.g.bo ∧ s0.g.re ≤ s1.g.re ∧
      (∀ k, k < s0.g.bo → HoonMap.get s1.g.blocks k = (HoonMap.get s0.g.blocks k).map (pre (P k))) ∧
      (∀ e ∈ entries laz, ∀ y, NMem e.2.sure.ned y → y = r ∨ y ∈ defsOf (P e.1)) ∧
      (∀ k, HoonMap.get s1.g.cond k ≠ HoonMap.get s0.g.cond k → ∃ tag, HoonMap.get s1.g.cond k = some (r, tag)) ∧
      ∀ y, y < s0.g.re → Defd s1.g.blocks y →
        Defd s0.g.blocks y ∨ y = r ∨ ∃ e ∈ entries laz, NMem e.2.sure.ned y := by
  obtain ⟨g, sf⟩ := s0
  have hsf : sf = HoonMap.empty := Classical.not_not.mp hs
  subst hsf
  have gx' : GXD D g (sarR laz) := gxd_floor (fun _ _ => Nat.le_refl _) gx fun y => by
    simp only [List.count_append]; omega
  -- the collapse on `CM`
  have L := collapseLazyAtomLS_lifts HoonMap.empty ⟨laz, th⟩
    (fun r o => Compiler.lazyAll_of (fun o' _ => Or.inl (HoonMap.get_empty _)) o _) g
  rw [L] at e0
  obtain ⟨⟨a, g1⟩, e0', hh⟩ := Option.map_eq_some_iff.mp e0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
  have hfree : HoonMap.get g.blocks g.bo = Option.none := by
    cases e : HoonMap.get g.blocks g.bo with
    | none => rfl
    | some b => exact absurd (hc.rg.lab _ b e) (Nat.lt_irrefl _)
  obtain ⟨P, hbo, hre, hdr, hblk, PF, hcov, hdefd⟩ := collapseL_open hc.rg.drop hfree e0'
  obtain ⟨hrg1, -, hpost⟩ := (hr_collapseLazyAtomL (A := fun _ => False) (T := fun _ => True) 0 ⟨laz, th⟩).run g _ g1
    hc.rg ⟨hc.jf _ (List.mem_cons_self ..) th (List.mem_singleton_self _), Nat.zero_le _⟩ e0'
  -- the entries' registers are below `re`
  have hlt : ∀ e ∈ entries laz, ∀ y, NMem e.2.sure.ned y → y < g.re := fun e he y hy => by
    have hm : y ∈ sarR laz := List.mem_append_right _ (mem_regsL.mpr ⟨e, he, hy⟩)
    have c := gx' y
    have c1 := List.count_pos_iff.mpr hm
    exact Nat.lt_of_not_le fun hge => by rw [if_pos hge] at c; omega
  refine ⟨P, rfl, ?_, hrg1, (hpost r o rfl).1, hbo, hre, hblk, fun e he y hy => ?_, PF.2, fun y hy hD => ?_⟩
  · -- the root's registers are dropped
    have G := gxd_tieF hT gx'
    refine hc.dropSub hT gx' (fun y hy => by
        rw [show reqPot (HoonMap.empty : Map SoftCall) = ([] : List Nat) from mapPot_empty _]
        exact List.not_mem_nil) (fun z q hw => ?_) (fun z q hw => ?_)
    · rcases tw_treeEs.mp hw with ⟨-, hq⟩ | hen
      · simp [Sure.bunt, flattenNeed] at hq
      · rw [entries_mk] at hen; exact tw_treeEs.mpr (Or.inr hen)
    · rcases tw_treeEs.mp hw with ⟨-, hq⟩ | hen
      · refine Or.inr fun hm => ?_
        have hm' : q ∈ regsL (entries laz) := by
          unfold sarR at hm
          rw [entries_mk] at hm
          rcases List.mem_append.mp hm with h | h
          · simp [Sure.bunt, flattenNeed] at h
          · exact h
        have c := G q
        have c1 := List.count_pos_iff.mpr hq
        have c2 := List.count_pos_iff.mpr hm'
        simp only [sarR, List.count_append] at c
        omega
      · exact Or.inl (tw_treeEs.mpr (Or.inr (by rw [entries_mk]; exact hen)))
  · rcases hcov e he y hy with h | h | h
    · exact Or.inl h
    · exact absurd (hlt e he y hy) (Nat.not_lt.mpr h)
    · exact Or.inr h
  · rcases hdefd y hD with h | h | h | h
    · exact Or.inl h
    · exact absurd hy (Nat.not_lt.mpr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- **The field `colInc` of the family's bundle where the soft map is empty** (track CU9): `+collapse-lazy-atom`
answering `pro`, then `%4`'s fresh argument register and its increment block, ONE step.  The block is new, defines
`pro` and is the new goal's target. -/
theorem condFam_colIncE {D : Comp.Gen Map → Nat → Nat} (pro o : Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S))
    (γ : List Nat) (Gs : List (GEl S (List Nat))) (hT : TieD (some (keyDK fun _ => false)) true R Gs D)
    (s0 s1 : GenSf Map) (x : Nat × Nat) (s' : GenSf Map) {X : List Nat}
    (hc : CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs) s0) (hs : ¬ SoftNE s0)
    (gx : GXD D s0.g (X ++ sarR laz))
    (e0 : collapseLazyAtomLS ⟨laz, th⟩ s0 = some (some (pro, o), s1))
    (e : incO (fun m => liftS m) pro o s1 = some (x, s')) :
    CondFam g0 rid laz0 ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R, γ) :: Gs) s' := by
  obtain ⟨P, hsf, hc1, hrg1, hjo, hbo1, hre1, hblk1, hcov, hcond, hdef1⟩ :=
    condFam_colPre (ri := []) hT hc hs (by simpa using gx) e0
  obtain ⟨g1, sf1⟩ := s1
  have hsf' : sf1 = s0.soft := hsf
  subst hsf'
  unfold incO at e
  obtain ⟨arg, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨o', s3, e3, e⟩ := stateT_bind_some e
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨g2, e2', rfl⟩ := liftS_some e2
  obtain ⟨g3, e3', rfl⟩ := liftS_some e3
  obtain ⟨hrg2, hfr2, -, -⟩ := rg_qm (T := fun _ => True) QM.re' hrg1 e2'
  rw [re_apply] at e2'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2')
  have hge : g3 = Gen.emitted (⟨g1.re + 1, g1.bo, g1.id, g1.drop, g1.blocks, g1.tags, g1.cond⟩ : Comp.Gen Map)
      ⟨[], [Pole.inc g1.re pro], Termin.hop (jmp0 o)⟩ :=
    ((Prod.mk.inj (Option.some.inj ((emit_apply _ _).symm.trans e3'))).2).symm
  have R3 := rg_emitS (T := fun _ => True) (b := ⟨[], [Pole.inc g1.re pro], Termin.hop (jmp0 o)⟩) hrg2
    (fun j hj => by
      simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj; exact hjo.fr hfr2)
    (fun _ _ => trivial) (fun h2 => by simp [Compiler.twoWay] at h2)
  have hrg3 : RG g3 := hge ▸ R3.1
  have hj3 : JFit g3 (jmp0 g1.bo) := hge ▸ jfit_emitted hrg2 rfl
  obtain ⟨rfl, hg3⟩ := Raw.emit_eq e3' hrg2.drop
  have hfree2 : HoonMap.get g1.blocks g1.bo = Option.none := by
    cases e : HoonMap.get g1.blocks g1.bo with
    | none => rfl
    | some b => exact absurd (hrg1.lab _ b e) (Nat.lt_irrefl _)
  have hb3 : HoonMap.get g3.blocks g1.bo = some ⟨[], [Pole.inc g1.re pro], Termin.hop (jmp0 o)⟩ := by
    rw [hg3]; show HoonMap.get (HoonMap.put g1.blocks g1.bo _) g1.bo = _
    rw [HoonMap.get_put, if_pos rfl]
  have key := condFam_colStep (g1 := g1) (g' := g3) (r := pro) (oc := g1.bo) (od := g1.bo) (sur' := lazyReg g1.re) (Rs := [])
    hc1 rfl hbo1 hre1 hblk1 (fun e he => hcov e (by rw [entries_mk] at he; exact he)) hcond
    (fun y hy hD => (hdef1 y hy hD).imp id (Or.imp id fun ⟨e, he, h⟩ => ⟨e, by rw [entries_mk]; exact he, h⟩))
    hrg3 hj3 (by rw [hg3]; exact Nat.le_succ _) (by rw [hg3]; exact Nat.le_succ _)
    (fun k hk => by
      rw [hg3]; show HoonMap.get (HoonMap.put g1.blocks g1.bo _) k = _
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hk)])
    (by rw [hg3]) (Nat.le_refl _) ⟨_, hb3⟩ (Nat.le_refl _)
    (by
      obtain ⟨⟨o'', i⟩, h1, h2⟩ := defSite_of_mem hb3 (r := pro) (mem_blockDefs.mpr (Or.inr (by simp [defsOf, aliasDst])))
      cases h1
      exact ⟨i, h2⟩)
    (fun y hy hD => by
      rw [hg3] at hD
      rcases (defd_put (b := (⟨[], [Pole.inc g1.re pro], Termin.hop (jmp0 o)⟩ : Blob)) hfree2).mp hD with h | h
      · exact Or.inl h
      · simp [blockDefs, aliasDst] at h
        exact Or.inr h)
  exact key

/-- **The field `colForl` of the family's bundle where the soft map is empty** (track CU9): `+collapse-lazy-atom`
answering `r`, then `+forl` (the join with the parameter `r`, a definition at a new label), the test's register and
the test's block (the new goal's target), ONE step. -/
theorem condFam_colForlE {D : Comp.Gen Map → Nat → Nat} (r o : Nat) (reg : Option Nat)
    (tst : Nat → Jmp → Jmp → Termin) (rs : List (Sure S)) (laz : Lazy S) (th : Jmp) (R : List (Lazy S))
    (γ : List Nat) (Gs : List (GEl S (List Nat))) (ri : List Nat)
    (ht : ∀ q y n, getJmps (tst q y n) = [y, n])
    (hT : TieD (some (keyDK fun _ => false)) true R Gs D)
    (s0 s1 : GenSf Map) (x : Nat × Nat) (s' : GenSf Map) {X : List Nat}
    (hc : CondFam g0 rid laz0 ((CGoalL.next laz th, R, γ) :: Gs) s0) (hs : ¬ SoftNE s0)
    (gx : GXD D s0.g (X ++ (sarR laz ++ ri)))
    (e0 : collapseLazyAtomLS ⟨laz, th⟩ s0 = some (some (r, o), s1))
    (e : forlTestO (fun m => liftS m) r o reg tst s1 = some (x, s')) :
    CondFam g0 rid laz0 ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), rs.map ofSure ++ R, γ) :: Gs) s' := by
  obtain ⟨P, hsf, hc1, hrg1, hjo, hbo1, hre1, hblk1, hcov, hcond, hdef1⟩ := condFam_colPre hT hc hs gx e0
  obtain ⟨g1, sf1⟩ := s1
  have hsf' : sf1 = s0.soft := hsf
  subst hsf'
  unfold forlTestO at e
  obtain ⟨xf, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨r', s3, e3, e⟩ := stateT_bind_some e
  obtain ⟨oc, s4, e4, e⟩ := stateT_bind_some e
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨g2, e2', rfl⟩ := liftS_some e2
  -- `+forl`: three new blocks, the join `barg` with the parameter `r` at the old `bo`
  have hcnt := (dAx_defD.forl (Map := Map) r o) g1 xf g2 trivial e2'
  obtain ⟨hrg2, ⟨hfr2, -⟩, hx1, hx2⟩ := (hr_forl (T := fun _ => True) (A := fun _ => False) r o).run g1 xf g2 hrg1
    ⟨hjo, trivial⟩ e2'
  have hd1 : g1.drop = false := hrg1.drop
  rw [forl_apply] at e2'
  obtain ⟨-, hg2⟩ := Prod.mk.inj (Option.some.inj e2')
  have hget2 : ∀ k, k < g1.bo → HoonMap.get g2.blocks k = HoonMap.get g1.blocks k := fun k hk => by
    rw [← hg2]
    simp only [hd1, Bool.false_eq_true, if_false, HoonMap.get_put]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hbarg : HoonMap.get g2.blocks g1.bo = some ⟨[r], [], Termin.hop (jmp0 o)⟩ := by
    rw [← hg2]
    simp only [hd1, Bool.false_eq_true, if_false, HoonMap.get_put]
    rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
  have hbo2 : g2.bo = g1.bo + 3 := by rw [← hg2]
  have hre2 : g2.re = g1.re + 2 := by rw [← hg2]
  have hcd2 : g2.cond = g1.cond := by rw [← hg2]
  -- the test's register
  have h3 : ∃ g3, s3 = ⟨g3, s0.soft⟩ ∧ RG g3 ∧ g3.blocks = g2.blocks ∧ g3.bo = g2.bo ∧ g3.cond = g2.cond ∧
      g2.re ≤ g3.re ∧ ∀ j, JFit g2 j → JFit g3 j := by
    cases reg with
    | none =>
      obtain ⟨g3, e3', rfl⟩ := liftS_some e3
      obtain ⟨hrg3, hfr3, -, -⟩ := rg_qm (T := fun _ => True) QM.re' hrg2 e3'
      rw [re_apply] at e3'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e3')
      exact ⟨_, rfl, hrg3, rfl, rfl, rfl, Nat.le_succ _, fun j hj => hj.fr hfr3⟩
    | some q =>
      have e3' : (pure q : StateT (GenSf Map) Option Nat) ⟨g2, s0.soft⟩ = some (r', s3) := e3
      simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e3'
      obtain ⟨-, rfl⟩ := e3'
      exact ⟨g2, rfl, hrg2, rfl, rfl, rfl, Nat.le_refl _, fun j hj => hj⟩
  obtain ⟨g3, rfl, hrg3, hb3, hbo3, hcd3, hre3, hjf3⟩ := h3
  obtain ⟨g4, e4', rfl⟩ := liftS_some e4
  -- the test's block
  have hge : g4 = g3.emitted ⟨[], [], tst r' (jmp0 xf.1) (jmp0 xf.2)⟩ :=
    ((Prod.mk.inj (Option.some.inj ((emit_apply _ _).symm.trans e4'))).2).symm
  have hfj : finJumps (tst r' (jmp0 xf.1) (jmp0 xf.2)) = [jmp0 xf.1, jmp0 xf.2] := by rw [← getJmps_eq]; exact ht _ _ _
  have R4 := rg_emitS (T := fun _ => True) (b := ⟨[], [], tst r' (jmp0 xf.1) (jmp0 xf.2)⟩) hrg3
    (fun j hj => by
      have hj' : j ∈ [jmp0 xf.1, jmp0 xf.2] := hfj ▸ hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl
      · exact hjf3 _ hx1
      · exact hjf3 _ hx2)
    (fun _ _ => trivial)
    (fun _ j hj => by
      have hj' : j ∈ [jmp0 xf.1, jmp0 xf.2] := hfj ▸ hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl <;> rfl)
  have hrg4 : RG g4 := hge ▸ R4.1
  have hj4 : JFit g4 (jmp0 g3.bo) := hge ▸ jfit_emitted hrg3 rfl
  obtain ⟨rfl, hg4⟩ := Raw.emit_eq e4' hrg3.drop
  have hfree3 : HoonMap.get g3.blocks g3.bo = Option.none := by
    cases e : HoonMap.get g3.blocks g3.bo with
    | none => rfl
    | some b => exact absurd (hrg3.lab _ b e) (Nat.lt_irrefl _)
  have hget4 : ∀ k, k < g3.bo → HoonMap.get g4.blocks k = HoonMap.get g3.blocks k := fun k hk => by
    rw [hg4]; show HoonMap.get (HoonMap.put g3.blocks g3.bo _) k = _
    rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]
  have key := condFam_colStep (g1 := g1) (g' := g4) (r := r) (oc := g3.bo) (od := g1.bo) (sur' := lazyReg r') (Rs := rs)
    hc1 rfl hbo1 hre1 hblk1 (fun e he => hcov e (by rw [entries_mk] at he; exact he)) hcond
    (fun y hy hD => (hdef1 y hy hD).imp id (Or.imp id fun ⟨e, he, h⟩ => ⟨e, by rw [entries_mk]; exact he, h⟩))
    hrg4 hj4 (by rw [hg4]; show g1.bo ≤ g3.bo + 1; omega) (by rw [hg4]; show g1.re ≤ g3.re; omega)
    (fun k hk => by rw [hget4 k (by omega), hb3, hget2 k hk])
    (by rw [hg4]; show g3.cond = g1.cond; rw [hcd3, hcd2]) (by omega)
    ⟨_, by rw [hg4]; show HoonMap.get (HoonMap.put g3.blocks g3.bo _) g3.bo = _; rw [HoonMap.get_put, if_pos rfl]⟩
    (Nat.le_refl _)
    ⟨Option.none, ⟨[r], [], Termin.hop (jmp0 o)⟩, by rw [hget4 _ (by omega), hb3]; exact hbarg,
      List.mem_singleton_self _⟩
    (fun y hy hD => by
      by_cases hyr : y = r
      · exact Or.inr hyr
      refine Or.inl (Classical.byContradiction fun hn1 => ?_)
      rw [hg4] at hD
      rcases (defd_put (b := (⟨[], [], tst r' (jmp0 xf.1) (jmp0 xf.2)⟩ : Blob)) hfree3).mp hD with h | h
      · rw [hb3] at h
        have z1 := defD_zero.mpr hn1
        have c : defD g2 y + 0 + 0 ≤ defD g1 y + 0 + ([r] : List Nat).count y + fr g1.re g2.re y := hcnt.2.2.1 y
        have hr0 : ([r] : List Nat).count y = 0 := List.count_eq_zero.mpr fun h => hyr (List.mem_singleton.mp h)
        have hf : fr g1.re g2.re y = 0 := by unfold fr; rw [if_neg (by omega)]
        exact defD_zero.mp (by omega) h
      · simp [blockDefs, defsOf] at h)
  exact key

end Col

#check @condFam_colStep
#check @condFam_colPre
#check @condFam_colIncE
#check @condFam_colForlE
#check @collapseL_open
#check @colSrc_spec
#check @colOps_spec
#check @colGate_spec
#check @colWalk_spec

end Raw
end SkaModel
end Formalization
