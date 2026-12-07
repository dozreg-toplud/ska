import lemmas.Ska.MeanRunStep
import lemmas.Ska.DownParVRunAsk

/-!
# The soft asks at `MI` and `OS` (track W28s)

The asking steps (`+kern` under `+kerf` and `+lazy-shut`, `+mede`, `+collapse-lazy-atom`) walk a tree of the
stack and, at a node whose label holds a soft entry, ask (`+soft-ask`) a part of the node's target.  An
ask grows the entry's `req` (`SoftMono`, `Ska/MeanRun.lean`): `OS`, `MI.tree` and `MI.klt` are monotone under
it, and `MI.tie` at an ask that makes a `%mean` entry's `req` non-empty is `MeanTieAsk`'s content
(`MI.ask`).  Here it is read off the node:

* `Bonded sf k`: no `%mean` entry keyed at `k` has its head at `k` (every `%mean` entry is past its
  `+soft-bond`; EXECUTED, scratch `w28s/BondTest.lean`: before and after every sub-run, `MeanForkCheck`'s
  396 witness runs and the registered corpus, nothing fails).
* `MW Gs R g0 sf0`: the walk's invariant, `MI` and `OS` at the stack the walk started at, the soft map
  grown by asks from `sf0`, what `MeanTie` reads grown from `g0`, `re` at least `R`.
* `MQ o R0 g0 sf0`: the node clause, read at the start state as `DI`'s `AskV` is: the label `Bonded`, the
  tree clause (`MeanSureAt`, `MI.tree` there), the node's registers below `R0`, and no `%mean` entry at the
  walk's top label `o` (its source is the fresh register, not a proxy).
* At an ask the root of a `%mean` entry's need is in the asked need (`SureRoot` at the node: a pure path,
  no looks, so `+sure-require-look` keeps it, `SureOK.old`), not as the source (the source is fresh), or
  in the old `req`, or defined; the source is a key of `cond` (`proxy`).
* **`kcsMW_kernGate`**, **`mw_kernS`** (`+kern` keeps `MI` and `OS` at the stack it walks).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **No unbonded `%mean` entry at `k`**: a `%mean` entry keyed at `k` has its head elsewhere. -/
def Bonded (sf : Map SoftCall) (k : Nat) : Prop := ∀ c, HoonMap.get sf k = some c → c.kin = 2 → c.head ≠ k

theorem Bonded.mono {sf0 sf : Map SoftCall} {k : Nat} (h : Bonded sf0 k) (hm : SoftMono sf0 sf) : Bonded sf k :=
  fun c hc hkin => by
    obtain ⟨c0, h0, ek, eh, -, -⟩ := hm k c hc
    rw [eh]; exact h c0 h0 (ek.symm.trans hkin)

/-- **`OS` after an ask** (monotone: a live key only becomes not live). -/
theorem os_ask {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} {o : Nat} {q : Nat × Need} {c : SoftCall}
    (O : OS Gs s) (hc : HoonMap.get s.soft o = some c) :
    OS Gs ⟨s.g, HoonMap.put s.soft o { c with req := q :: c.req }⟩ :=
  allOneSide_grow O (SoftMono.ask (SoftMono.refl _) hc) fun _ h => h

/-- **The walk's invariant at `MI` and `OS`** (track W28s). -/
def MW {Γ : Type} (Gs : List (GEl S Γ)) (R : Nat) (g0 : Comp.Gen Map) (sf0 : Map SoftCall) (s : GenSf Map) : Prop :=
  MI Gs s ∧ OS Gs s ∧ SoftMono sf0 s.soft ∧ TieKeep g0 s.g ∧ R ≤ s.g.re

/-- **The node clause of an ask at `MI`** (track W28s), read at the start state: the label `Bonded`, the tree
clause there, the node's registers below `R0`, and no `%mean` entry at the walk's top label `o`. -/
def MQ (o R0 : Nat) (g0 : Comp.Gen Map) (sf0 : Map SoftCall) (oL : Nat) (sur : Sure S) : Prop :=
  Bonded sf0 oL ∧ MeanSureAt g0 sf0 oL sur ∧ (∀ p, NMem sur.ned p → p < R0) ∧
    (oL = o → ∀ c, HoonMap.get sf0 oL = some c → c.kin ≠ 2)

section W
variable {Γ : Type} {Gs : List (GEl S Γ)} {R : Nat} {g0 : Comp.Gen Map} {sf0 : Map SoftCall}

theorem MW.weak {R' : Nat} {s : GenSf Map} (h : MW Gs R g0 sf0 s) (hR : R' ≤ R) : MW Gs R' g0 sf0 s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Nat.le_trans hR h.2.2.2.2⟩

/-- A lifted neutral step that grows `re` keeps the walk's invariant. -/
theorem kcsMW_lift {α : Type} {m : CM Map α} (hn : NC m) (hr : RB (Map := Map) m) :
    KCS (MW Gs R g0 sf0) (liftS m) :=
  ⟨fun s x s' e hI => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    have T := hn.tg s.g x g' hI.1.lab e'
    exact ⟨mi_neutral hn.fnj hn.tg e' hI.1, allOneSide_grow hI.2.1 (.refl _) T.ops, hI.2.2.1, hI.2.2.2.1.trans T,
      Nat.le_trans hI.2.2.2.2 (hr _ _ _ e').1⟩⟩

theorem rb_sureRequireLook (sur : Sure S) : RB (Map := Map) (sureRequireLook sur) := fun g x g' e => by
  have L := sureRequireLook_spec e
  obtain ⟨k, rfl⟩ := L.gen
  exact ⟨L.le, Nat.le_refl _⟩

/-- **`MW` after an ask** at an entry whose root (at a `%mean` entry, read at the start) is in the asked
need, in the old `req` or defined, with a source that is not a register of the need and, at a `%mean`
entry, defined or a key of `cond`. -/
theorem mw_ask {s : GenSf Map} {oL src : Nat} {N : Need} {c : SoftCall} (hI : MW Gs R g0 sf0 s)
    (hc : HoonMap.get s.soft oL = some c) (hout : src ∉ flattenNeed N)
    (hroot : ∀ c0, HoonMap.get sf0 oL = some c0 → c0.kin = 2 → ∀ r, NRoot c0.ned r →
      r ∈ reqRegs src N ∨ r ∈ reqRegsC c0 ∨ OpDefd g0.blocks r)
    (hsrc : c.kin = 2 → OpDefd s.g.blocks src ∨ (HoonMap.get s.g.cond src).isSome = true) :
    MW Gs R g0 sf0 ⟨s.g, HoonMap.put s.soft oL { c with req := (src, N) :: c.req }⟩ := by
  refine ⟨hI.1.ask hc hout fun hkin => ⟨fun r hr => ?_, hsrc hkin⟩, os_ask hI.2.1 hc, hI.2.2.1.ask hc, hI.2.2.2.1,
    hI.2.2.2.2⟩
  obtain ⟨c0, h0, ek, -, en, er⟩ := hI.2.2.1 oL c hc
  rcases hroot c0 h0 (ek.symm.trans hkin) r (by rw [← en]; exact hr) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (reqRegsC_mono er h))
  · exact Or.inr (Or.inr (hI.2.2.2.1.ops r h))

/-- **`+soft-ask`** at a state of the walk, under the conditions of `mw_ask` there. -/
theorem mw_softAsk {s s' : GenSf Map} {u : Unit} {oL src : Nat} {N : Need} (hI : MW Gs R g0 sf0 s)
    (e : (softAsk oL src N : CMS Map Unit) s = some (u, s')) (hout : src ∉ flattenNeed N)
    (hroot : ∀ c0, HoonMap.get sf0 oL = some c0 → c0.kin = 2 → ∀ r, NRoot c0.ned r →
      r ∈ reqRegs src N ∨ r ∈ reqRegsC c0 ∨ OpDefd g0.blocks r)
    (hsrc : s.g.drop = false → ∀ c, HoonMap.get s.soft oL = some c → c.kin = 2 →
      OpDefd s.g.blocks src ∨ (HoonMap.get s.g.cond src).isSome = true) :
    MW Gs R g0 sf0 s' := by
  unfold softAsk at e
  split at e
  · cases e; exact hI
  · rename_i hd
    obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    exact mw_ask hI hc hout hroot (hsrc (by simpa using hd) c hc)

/-- **`+soft-ask`** under the conditions of `mw_ask` at every state of the walk. -/
theorem kcsMW_softAsk {oL src : Nat} {N : Need} (hout : src ∉ flattenNeed N)
    (hroot : ∀ c0, HoonMap.get sf0 oL = some c0 → c0.kin = 2 → ∀ r, NRoot c0.ned r →
      r ∈ reqRegs src N ∨ r ∈ reqRegsC c0 ∨ OpDefd g0.blocks r)
    (hsrc : ∀ s : GenSf Map, MW Gs R g0 sf0 s → s.g.drop = false → ∀ c, HoonMap.get s.soft oL = some c → c.kin = 2 →
      OpDefd s.g.blocks src ∨ (HoonMap.get s.g.cond src).isSome = true) :
    KCS (MW Gs R g0 sf0) (softAsk oL src N : CMS Map Unit) :=
  ⟨fun s _ _ e hI => mw_softAsk hI e hout hroot (hsrc s hI)⟩

/-- **The root at an asked node**: a `%mean` entry's root kept by the node's sure need (`SureRoot`) is in the
looked-at need, which is not none; with a fresh source it is in the need not as the source. -/
theorem root_asked {sur : Sure S} {ned : Need} {xs : List Nat} {g1 g2 : Comp.Gen Map} {src r : Nat}
    (L : SureOK sur.ned xs g1 g2 ned) (hxs : HoonSet.toList sur.lok = xs) (hne : ned ≠ Need.none)
    (hsrc : ∀ p, NMem ned p → p < src) (h : SureRoot sur r) : r ∈ reqRegs src ned := by
  obtain ⟨h1, h2⟩ := h
  have hsame : ned = sur.ned := L.same fun x hx => by rw [← hxs, h2] at hx; cases hx
  rcases h1 with h1 | h1
  · exact absurd (hsame.trans h1) hne
  · have hm : NMem ned r := L.old r h1.nmem
    unfold reqRegs
    exact List.mem_filter.mpr ⟨(mem_flatten _ _).mpr hm, by simpa using Nat.ne_of_lt (hsrc r hm)⟩

/-- **The root clause of an ask from the node clause** (`MQ`): at a `%mean` entry (bonded), the tree clause
gives the root in the looked-at need (`root_asked`), in the old `req`, or defined. -/
theorem hroot_of {o R0 oL src : Nat} {sur : Sure S} {ned : Need} {g1 g2 : Comp.Gen Map}
    (hq : MQ o R0 g0 sf0 oL sur) (L : SureOK sur.ned (HoonSet.toList sur.lok) g1 g2 ned) (hne : ned ≠ Need.none)
    (hsrc : ∀ p, NMem ned p → p < src) :
    ∀ c0, HoonMap.get sf0 oL = some c0 → c0.kin = 2 → ∀ r, NRoot c0.ned r →
      r ∈ reqRegs src ned ∨ r ∈ reqRegsC c0 ∨ OpDefd g0.blocks r := fun c0 h0 hkin r hr =>
  (hq.2.1 c0 h0 hkin (hq.1 c0 h0 hkin) r hr).imp_left fun h => root_asked L rfl hne hsrc h

/-- **`proxy`'s source**: the old `re`, a key of `cond` when not dropping. -/
theorem proxy_src {r o p : Nat} {g g' : Comp.Gen Map} (h : (proxy r o : CM Map Nat) g = some (p, g')) :
    p = g.re ∧ (g'.drop = false → (HoonMap.get g'.cond p).isSome = true) := by
  unfold proxy at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, fun hd => by simp_all⟩
  · obtain ⟨tag, -, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact ⟨rfl, fun _ => by simp [HoonMap.get_put]⟩

/-- **`+kern`'s gate** at a node meeting the node clause, from the walk's invariant at `R` above the kerned
register `r` (which is at least `R0`). -/
theorem kcsMW_kernGate (r o oL : Nat) (sur : Sure S) {R0 : Nat} (h0 : R0 ≤ r) (hr : r < R) (hq : MQ o R0 g0 sf0 oL sur) :
    KCS (MW Gs R g0 sf0) (do
      let ned ← liftS (sureRequireLook sur)
      if ned = Need.none then pure () else do
      let src ← (if oL = o then pure r else liftS (proxy r oL) : CMS Map Nat)
      withSoft fun sf => if sf oL then softAsk oL src ned else do
      let ops ← liftS (kernNeed src ned)
      liftS (addOps oL ops) : CMS Map Unit) :=
  ⟨fun s x s' e0 hI => by
    rw [bindS_apply] at e0
    obtain ⟨⟨ned, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e0
    clear e0
    have I1 := (kcsMW_lift (Gs := Gs) (R := R) (g0 := g0) (sf0 := sf0) (nc_sureRequireLook sur)
      (rb_sureRequireLook sur)).keep s ned s1 e1 hI
    obtain ⟨g1, e1', rfl⟩ := liftS_some e1
    have L := sureRequireLook_spec e1'
    -- the looked-at need's registers: the node's (below `R0`) or fresh (from `s.g.re` on)
    have hreg : ∀ p, NMem ned p → p < R0 ∨ (s.g.re ≤ p ∧ p < g1.re) := fun p hp =>
      (L.mem p hp).imp_left (hq.2.2.1 p)
    have hK : ∀ src, KCS (MW Gs R g0 sf0) (do
        let ops ← liftS (kernNeed src ned)
        liftS (addOps oL ops) : CMS Map Unit) := fun src =>
      KCS.bind' (kcsMW_lift (nc_kernLoop _ _ _) fun g x g' e => kur_rbP (kur_kernNeed dAx_noD _ _) g x g' trivial e)
        fun ops => kcsMW_lift (NC.addOps' _ _) (rb_addOps _ _)
    dsimp only at e
    split at e
    · simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e; exact I1
    rename_i hne
    by_cases ho : oL = o
    · subst ho
      rw [if_pos rfl] at e
      refine (KCS.withSoft' fun sf => KCS.ite' _ (kcsMW_softAsk ?_ ?_ ?_) (hK r)).keep _ x s' e I1
      · intro hm
        rcases hreg r ((mem_flatten _ _).mp hm) with h | h
        · omega
        · exact absurd (Nat.lt_of_lt_of_le hr (Nat.le_trans hI.2.2.2.2 h.1)) (Nat.lt_irrefl _)
      · intro c0 h0 hkin; exact absurd hkin (hq.2.2.2 rfl c0 h0)
      · intro s2 I2 _ c hc hkin
        obtain ⟨c0, h0, ek, -⟩ := I2.2.2.1 oL c hc
        exact absurd (ek.symm.trans hkin) (hq.2.2.2 rfl c0 h0)
    · rw [if_neg ho, bindS_apply] at e
      obtain ⟨⟨src, s2⟩, e2, e3⟩ := Option.bind_eq_some_iff.mp e
      have I2 := (kcsMW_lift (Gs := Gs) (R := R) (g0 := g0) (sf0 := sf0) (NC.proxy' r oL) (rb_proxy r oL)).keep
        _ src s2 e2 I1
      obtain ⟨g2, e2', rfl⟩ := liftS_some e2
      obtain ⟨rfl, hck⟩ := proxy_src e2'
      have hlt : ∀ p, NMem ned p → p < g1.re := fun p hp => by
        rcases hreg p hp with h | h
        · exact Nat.lt_of_lt_of_le h (Nat.le_trans h0 (Nat.le_trans (Nat.le_of_lt hr)
            (Nat.le_trans hI.2.2.2.2 L.le)))
        · exact h.2
      unfold withSoft at e3
      dsimp only at e3
      split at e3
      · exact mw_softAsk I2 e3 (fun hm => Nat.lt_irrefl _ (hlt _ ((mem_flatten _ _).mp hm))) (hroot_of hq L hne hlt)
          fun hd _ _ _ => Or.inr (hck hd)
      · exact (hK g1.re).keep _ x s' e3 I2⟩

end W

/-- `Nodes` as a clause at every entry of `treeEs`. -/
theorem nodes_all {P : Nat → Sure S → Prop} {t : Nat} {laz : Lazy S} (h : Nodes P t laz) :
    ∀ y ∈ treeEs laz t, P y.1 y.2.sure := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h.1
  · exact h.2 y hy

theorem nodes_of {P : Nat → Sure S → Prop} {t : Nat} {laz : Lazy S} (h : ∀ y ∈ treeEs laz t, P y.1 y.2.sure) :
    Nodes P t laz :=
  ⟨h _ (List.mem_cons_self ..), fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- **`+kern` at `MI` and `OS`** (track W28s): at a stack holding the walked tree, every node meeting the node
clause at the start (`MQ`: the top label `o`, the registers below the old `re`), `+kern` keeps `MI` and `OS`,
the soft map grows by asks, what `MeanTie` reads grows; its register is the old `re`, below the new. -/
theorem mw_kernS {Γ : Type} {Gs : List (GEl S Γ)} {o : Nat} {laz : Lazy S} {s s' : GenSf Map} {r : Nat}
    (e : kernS o laz s = some (r, s')) (D : MI Gs s) (O : OS Gs s) (hn : Nodes (MQ o s.g.re s.g s.soft) o laz) :
    r = s.g.re ∧ MW Gs (s.g.re + 1) s.g s.soft s' := by
  unfold kernS at e
  rw [bindS_apply] at e
  obtain ⟨⟨r1, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  clear e
  have I1 := (kcsMW_lift (Gs := Gs) (R := s.g.re) (g0 := s.g) (sf0 := s.soft) NC.re' rb_re).keep s r1 s1 e1
    ⟨D, O, .refl _, .refl _, Nat.le_refl _⟩
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  obtain ⟨rfl, rfl⟩ := re_eq e1'
  have I1' : MW Gs (s.g.re + 1) s.g s.soft ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ :=
    ⟨I1.1, I1.2.1, I1.2.2.1, I1.2.2.2.1, Nat.le_refl _⟩
  dsimp only at e2
  rw [bindS_apply, getS_apply] at e2
  dsimp only [Option.bind] at e2
  split at e2
  · simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact ⟨rfl, I1'⟩
  · rw [bindS_apply] at e2
    obtain ⟨⟨u, s2⟩, e3, e4⟩ := Option.bind_eq_some_iff.mp e2
    simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e4
    obtain ⟨rfl, rfl⟩ := e4
    exact ⟨rfl, (kcsN_walkLazyS (I := MW Gs (s.g.re + 1) s.g s.soft) (Q := MQ o s.g.re s.g s.soft)
      (fun oL sur hq => kcsMW_kernGate s.g.re o oL sur (Nat.le_refl _) (Nat.lt_succ_self _) hq) o laz hn).keep
      _ _ _ e3 I1'⟩

/-- **No `%mean` entry at the fresh `bo`**: a `%mean` entry is bonded (`Bonded`), so keyed below `bo` (`MI.klt`). -/
theorem MI.noMeanAt {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : MI Gs s) (hB : ∀ k, Bonded s.soft k)
    {k : Nat} (hk : s.g.bo ≤ k) : ∀ c, HoonMap.get s.soft k = some c → c.kin ≠ 2 := fun c hc hkin =>
  absurd (D.klt k c hc (hB k c hc hkin)) (Nat.not_lt.mpr hk)

/-- **`hkerf` at `MI` and `OS`** (track W28s): the kerf's hop (`mi_hop`, `os_hop`), `+kern` over the top's tree
at the hop's label (`mw_kernS`: each node an entry of the top, its tree clause from `MI.tree`, its registers
below `re` from `DI`, the hop's label fresh so no `%mean` entry there), and the kerned tree at the hop, whose one
entry is at a label with no `%mean` entry.  Needs every `%mean` entry bonded (`Bonded`) before the step. -/
theorem mo_kerf {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hth : NoA nex.th)
    (s : GenSf Map) (x : Nat × Nat) (s' : GenSf Map) (e : kerfS nex s = some (x, s'))
    (D : DI ((nex.goal, R, γ) :: Gs) s) (M : MI ((nex.goal, R, γ) :: Gs) s) (O : OS ((nex.goal, R, γ) :: Gs) s)
    (hB : ∀ k, Bonded s.soft k) :
    MI ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' ∧
      OS ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' := by
  unfold kerfS at e
  rw [bindS_apply] at e
  obtain ⟨⟨o, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  clear e
  dsimp only at e2
  rw [bindS_apply] at e2
  obtain ⟨⟨r, s2⟩, e3, e4⟩ := Option.bind_eq_some_iff.mp e2
  clear e2
  simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl⟩ := e4
  have hj : ∀ j ∈ getJmps (⟨[], [], Termin.hop nex.th⟩ : Blob).fin, NoA j := fun j hj => by
    simp [getJmps] at hj; subst hj; exact hth
  have M1 := mi_hop _ nex.laz nex.th R γ Gs rfl hj rfl s o s1 e1 M
  have O1 := os_hop _ nex.laz nex.th R γ Gs s o s1 e1 M O
  have D1 := di_hop _ nex.laz nex.th R γ Gs rfl hj rfl s o s1 e1 D
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  obtain ⟨rfl, -⟩ := emit_lab e1'
  -- no `%mean` entry at the hop's label (fresh before the step)
  have hno : ∀ c, HoonMap.get s.soft s.g.bo = some c → c.kin ≠ 2 := M.noMeanAt hB (Nat.le_refl _)
  have hsub : ∀ y ∈ treeEs nex.laz s.g.bo, y ∈ elEs ((CGoalL.next nex.laz (jmp0 s.g.bo), R, γ) : GEl S Γ) :=
    fun y hy => by simp only [elEs, gTree_next, List.mem_append]; exact Or.inl hy
  have NT := nodes_all (nodes_tree D1 (List.mem_cons_self ..) hsub)
  have hn : Nodes (MQ s.g.bo g1.re g1 s.soft) s.g.bo nex.laz := nodes_of fun y hy =>
    ⟨hB y.1, M1.tree _ (List.mem_cons_self ..) y (hsub y hy), fun p hp => (NT y hy p hp).1,
      fun h => by rw [h]; exact hno⟩
  obtain ⟨-, M2, O2, SM, -, -⟩ := mw_kernS e3 M1 O1 hn
  have hno2 : ∀ c, HoonMap.get s2.soft s.g.bo = some c → c.kin ≠ 2 := fun c hc => by
    obtain ⟨c0, h0, ek, -⟩ := SM _ c hc
    rw [ek]; exact hno c0 h0
  refine ⟨M2.frame (TieKeep.refl _) M2.lab (Nat.le_refl _) fun e' he' p hp => ?_, ?_⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · rw [elEs_next] at hp
      rcases List.mem_append.mp hp with hp | hp
      · simp only [treeEs, entries_ofSure, List.mem_singleton] at hp
        subst hp
        exact Or.inr (Or.inr fun c hc hkin => absurd hkin (hno2 c hc))
      · exact Or.inl ⟨_, List.mem_cons_self .., by rw [elEs_next]; exact List.mem_append_right _ hp⟩
    · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', hp⟩
  · rw [os_cons, elTrees_next] at O2 ⊢
    simp only [List.cons_append] at O2 ⊢
    exact allOneSide_append (A := [ofSure _]) (fun t ht l hl => by
      simp only [List.mem_singleton] at ht; subst ht; rw [entries_ofSure] at hl; cases hl)
      (allOneSide_sublist O2 (List.sublist_cons_self _ _))

#check @nodes_all
#check @nodes_of
#check @mw_kernS
#check @MI.noMeanAt
#check @mo_kerf

#check @Bonded
#check @Bonded.mono
#check @os_ask
#check @MW
#check @MQ
#check @MW.weak
#check @kcsMW_lift
#check @rb_sureRequireLook
#check @mw_ask
#check @mw_softAsk
#check @kcsMW_softAsk
#check @root_asked
#check @hroot_of
#check @proxy_src
#check @kcsMW_kernGate

/-- **`hlazyShut` at `MI` and `OS`** (track W28s): the first rider, read at the goal's target `o`, kerned there
(`mw_kernS`: each node an entry of the rider, its tree clause from `MI.tree`, its registers below `re` from
`DI`); the kerned rider's one entry is at `o`.  Needs every `%mean` entry bonded and no `%mean` entry at `o`
(at both call sites `o` is the label emitted just before, so this is `MI.noMeanAt` there). -/
theorem mo_lazyShut {Γ : Type} (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : Lazy S) (s' : GenSf Map) (e : lazyShutS o laz s = some (x, s'))
    (D : DI ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s) (M : MI ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s)
    (O : OS ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s) (hB : ∀ k, Bonded s.soft k)
    (ho : ∀ c, HoonMap.get s.soft o = some c → c.kin ≠ 2) :
    MI ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s' ∧ OS ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s' := by
  unfold lazyShutS withSoft at e
  dsimp only at e
  split at e
  · simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨M, O⟩
  rw [bindS_apply] at e
  obtain ⟨⟨r, s2⟩, e2, e4⟩ := Option.bind_eq_some_iff.mp e
  clear e
  simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl⟩ := e4
  have hsub : ∀ y ∈ treeEs laz o, y ∈ elEs ((CGoalL.next l0 (jmp0 o), laz :: R, γ) : GEl S Γ) := fun y hy => by
    simp only [elEs, List.flatMap_cons, List.mem_append]
    exact Or.inr (Or.inl (by simpa [riderEs, gTgts, treeEs, jmp0] using hy))
  have NT := nodes_all (nodes_tree D (List.mem_cons_self ..) hsub)
  have hn : Nodes (MQ o s.g.re s.g s.soft) o laz := nodes_of fun y hy =>
    ⟨hB y.1, M.tree _ (List.mem_cons_self ..) y (hsub y hy), fun p hp => (NT y hy p hp).1,
      fun h => by rw [h]; exact ho⟩
  obtain ⟨-, M2, O2, SM, -, -⟩ := mw_kernS e2 M O hn
  have hno2 : ∀ c, HoonMap.get s2.soft o = some c → c.kin ≠ 2 := fun c hc => by
    obtain ⟨c0, h0, ek, -⟩ := SM _ c hc
    rw [ek]; exact ho c0 h0
  refine ⟨M2.frame (TieKeep.refl _) M2.lab (Nat.le_refl _) fun e' he' p hp => ?_, ?_⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · simp only [elEs_next, List.flatMap_cons, List.mem_append] at hp
      rcases hp with hp | hp | hp
      · exact Or.inl ⟨_, List.mem_cons_self .., by
          simp only [elEs_next, List.flatMap_cons, List.mem_append]; exact Or.inl hp⟩
      · simp only [treeEs, entries_ofSure, List.mem_singleton] at hp
        subst hp
        exact Or.inr (Or.inr fun c hc hkin => absurd hkin (hno2 c hc))
      · exact Or.inl ⟨_, List.mem_cons_self .., by
          simp only [elEs_next, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr hp)⟩
    · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', hp⟩
  · rw [os_cons, elTrees_next] at O2 ⊢
    simp only [List.cons_append] at O2 ⊢
    exact allOneSide_replace (A := [l0]) (t := laz) (B := R ++ Gs.flatMap elTrees) O2
      (fun l hl => by rw [entries_ofSure] at hl; cases hl)
      (by rw [entries_ofSure]; exact fun _ _ _ _ _ _ _ _ _ => List.Pairwise.nil)

#check @mo_lazyShut

end Raw
end SkaModel
end Formalization
