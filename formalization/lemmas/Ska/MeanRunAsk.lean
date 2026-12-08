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
* **`kcsMW_kernGate`**, **`mw_kernS`** (`+kern` keeps `MI` and `OS` at the stack it walks), **`mo_kerf`**,
  **`mo_lazyShut`** (the fields `kerf`, `lazyShut` of `kuStepsGS_DMO`), **`kcsMW_collapseGate`**,
  **`mo_collapse`** (`collapse`: at the collapse's label the source is the collapsed register, a register of
  the asked need, so that label must hold no soft entry, `hT`).
* `+mede` (track W28t): its loop asks PARTS of a node's need one after another and defines the other parts by
  `imm` at the node.  W28s feared a `%mean` root in a part still to come; but a kept root is at a PURE path of
  the need (`SureRoot`: every sibling on the way is `none`), so the loop meets it (an `imm` defines it, or an ask
  of a part holding it) before any other ask, and `MW` holds between any two steps: the pending clause
  **`MedeP`** (the root in the `req`, defined, or at a pure path of the part still to come), **`mw_crashInl`**,
  **`mw_medeLoop`**, **`kcsMW_medeGate`**, **`mo_mede`** (the field `mede` of `kuStepsGS_DMO`).  The asks'
  root clause is read at the current state (`mw_ask`, `mw_softAsk`; `MW.root` gives it from the start).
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

/-- **The pending clause of `+mede`'s loop** (track W28t) at the node's label `oL` and the part `N` of the
looked-at need still to be processed: each root of a `%mean` entry at `oL` is in its `req`, defined, or at a
PURE path of `N` (`PRoot`: every sibling on the way is `none`, so the loop meets the root, by an `imm` or an
ask of a part that holds it, before any other ask; this is why `MW` holds between two steps of the loop). -/
def MedeP (oL : Nat) (s : GenSf Map) (N : Need) : Prop :=
  ∀ c, HoonMap.get s.soft oL = some c → c.kin = 2 → ∀ r, NRoot c.ned r →
    r ∈ reqRegsC c ∨ OpDefd s.g.blocks r ∨ PRoot N r

theorem MedeP.mono {oL : Nat} {s s' : GenSf Map} {N : Need} (h : MedeP oL s N) (hm : SoftMono s.soft s'.soft)
    (hk : TieKeep s.g s'.g) : MedeP oL s' N := fun c hc hkin r hr => by
  obtain ⟨c0, h0, ek, -, en, er⟩ := hm oL c hc
  rcases h c0 h0 (ek.symm.trans hkin) r (by rw [← en]; exact hr) with h | h | h
  · exact Or.inl (reqRegsC_mono er h)
  · exact Or.inr (Or.inl (hk.ops r h))
  · exact Or.inr (Or.inr h)

theorem MedeP.of_none {oL : Nat} {s : GenSf Map} {N : Need} (h : MedeP oL s Need.none) : MedeP oL s N :=
  fun c hc hkin r hr => (h c hc hkin r hr).imp_right (Or.imp_right fun h' => by cases h')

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

/-- **The root clause of an ask at the current state** (track W28t) from the one read at the start (`SoftMono`,
`TieKeep`). -/
theorem MW.root {s : GenSf Map} {oL src : Nat} {N : Need} (hI : MW Gs R g0 sf0 s)
    (hroot : ∀ c0, HoonMap.get sf0 oL = some c0 → c0.kin = 2 → ∀ r, NRoot c0.ned r →
      r ∈ reqRegs src N ∨ r ∈ reqRegsC c0 ∨ OpDefd g0.blocks r) :
    ∀ c, HoonMap.get s.soft oL = some c → c.kin = 2 → ∀ r, NRoot c.ned r →
      r ∈ reqRegs src N ∨ r ∈ reqRegsC c ∨ OpDefd s.g.blocks r := fun c hc hkin r hr => by
  obtain ⟨c0, h0, ek, -, en, er⟩ := hI.2.2.1 oL c hc
  rcases hroot c0 h0 (ek.symm.trans hkin) r (by rw [← en]; exact hr) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (reqRegsC_mono er h))
  · exact Or.inr (Or.inr (hI.2.2.2.1.ops r h))

/-- **`MW` after an ask** at an entry whose root (at a `%mean` entry) is in the asked need, in its `req` or
defined, with a source that is not a register of the need and, at a `%mean` entry, defined or a key of `cond`
(track W28t: the root clause at the current state, `MW.root` gives it from the start). -/
theorem mw_ask {s : GenSf Map} {oL src : Nat} {N : Need} {c : SoftCall} (hI : MW Gs R g0 sf0 s)
    (hc : HoonMap.get s.soft oL = some c) (hout : src ∉ flattenNeed N)
    (hroot : c.kin = 2 → ∀ r, NRoot c.ned r → r ∈ reqRegs src N ∨ r ∈ reqRegsC c ∨ OpDefd s.g.blocks r)
    (hsrc : c.kin = 2 → OpDefd s.g.blocks src ∨ (HoonMap.get s.g.cond src).isSome = true) :
    MW Gs R g0 sf0 ⟨s.g, HoonMap.put s.soft oL { c with req := (src, N) :: c.req }⟩ :=
  ⟨hI.1.ask hc hout fun hkin => ⟨hroot hkin, hsrc hkin⟩, os_ask hI.2.1 hc, hI.2.2.1.ask hc, hI.2.2.2.1, hI.2.2.2.2⟩

/-- **`+soft-ask`** at a state of the walk, under the conditions of `mw_ask` there. -/
theorem mw_softAsk {s s' : GenSf Map} {u : Unit} {oL src : Nat} {N : Need} (hI : MW Gs R g0 sf0 s)
    (e : (softAsk oL src N : CMS Map Unit) s = some (u, s')) (hout : src ∉ flattenNeed N)
    (hroot : s.g.drop = false → ∀ c, HoonMap.get s.soft oL = some c → c.kin = 2 → ∀ r, NRoot c.ned r →
      r ∈ reqRegs src N ∨ r ∈ reqRegsC c ∨ OpDefd s.g.blocks r)
    (hsrc : s.g.drop = false → ∀ c, HoonMap.get s.soft oL = some c → c.kin = 2 →
      OpDefd s.g.blocks src ∨ (HoonMap.get s.g.cond src).isSome = true) :
    MW Gs R g0 sf0 s' := by
  unfold softAsk at e
  split at e
  · cases e; exact hI
  · rename_i hd
    obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    exact mw_ask hI hc hout (hroot (by simpa using hd) c hc) (hsrc (by simpa using hd) c hc)

/-- **`+soft-ask`** under the conditions of `mw_ask` at every state of the walk. -/
theorem kcsMW_softAsk {oL src : Nat} {N : Need} (hout : src ∉ flattenNeed N)
    (hroot : ∀ c0, HoonMap.get sf0 oL = some c0 → c0.kin = 2 → ∀ r, NRoot c0.ned r →
      r ∈ reqRegs src N ∨ r ∈ reqRegsC c0 ∨ OpDefd g0.blocks r)
    (hsrc : ∀ s : GenSf Map, MW Gs R g0 sf0 s → s.g.drop = false → ∀ c, HoonMap.get s.soft oL = some c → c.kin = 2 →
      OpDefd s.g.blocks src ∨ (HoonMap.get s.g.cond src).isSome = true) :
    KCS (MW Gs R g0 sf0) (softAsk oL src N : CMS Map Unit) :=
  ⟨fun s _ _ e hI => mw_softAsk hI e hout (fun _ => hI.root hroot) (hsrc s hI)⟩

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
      · exact mw_softAsk I2 e3 (fun hm => Nat.lt_irrefl _ (hlt _ ((mem_flatten _ _).mp hm)))
          (fun _ => I2.root (hroot_of hq L hne hlt))
          fun hd _ _ _ => Or.inr (hck hd)
      · exact (hK g1.re).keep _ x s' e3 I2⟩

/-- **`+collapse-lazy-atom`'s gate** (track W28s): at the walk's top label `o` (whose source is the collapsed
register `r`, a register of the asked need) no soft entry at all, so no ask; elsewhere the node clause, and
the source a proxy (fresh, a key of `cond`). -/
theorem kcsMW_collapseGate (r o oL : Nat) (sur : Sure S) {R0 : Nat} (h0 : R0 ≤ R)
    (hq : (oL = o → HoonMap.get sf0 oL = Option.none) ∧ (oL ≠ o → MQ o R0 g0 sf0 oL sur)) :
    KCS (MW Gs R g0 sf0) (collapseGateS r o oL sur : CMS Map Unit) :=
  ⟨fun s x s' e0 hI => by
    unfold collapseGateS at e0
    rw [bindS_apply] at e0
    obtain ⟨⟨ned, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e0
    clear e0
    have I1 := (kcsMW_lift (Gs := Gs) (R := R) (g0 := g0) (sf0 := sf0) (nc_sureRequireLook sur)
      (rb_sureRequireLook sur)).keep s ned s1 e1 hI
    obtain ⟨g1, e1', rfl⟩ := liftS_some e1
    have L := sureRequireLook_spec e1'
    have hlt : ∀ p, NMem ned p → oL ≠ o → p < g1.re := fun p hp ho => by
      rcases L.mem p hp with h | h
      · exact Nat.lt_of_lt_of_le ((hq.2 ho).2.2.1 p h) (Nat.le_trans h0 (Nat.le_trans hI.2.2.2.2 L.le))
      · exact h.2
    -- the asking branch, at a need that is not none
    have hC : ned ≠ Need.none → ∀ {x : Unit} {s' : GenSf Map},
        (do let src ← liftS (if oL = o then pure r else proxy r oL : CM Map Nat)
            crashNeedS oL (Sum.inr src) ned : CMS Map Unit) ⟨g1, s.soft⟩ = some (x, s') → MW Gs R g0 sf0 s' := by
      intro hne x s' e
      rw [bindS_apply] at e
      obtain ⟨⟨src, s2⟩, e2, e3⟩ := Option.bind_eq_some_iff.mp e
      have I2 := (kcsMW_lift (Gs := Gs) (R := R) (g0 := g0) (sf0 := sf0) (NC.ite' _ (NC.pure' _) (NC.proxy' _ _))
        (rb_ite _ (rb_pure _) (rb_proxy _ _))).keep _ src s2 e2 I1
      obtain ⟨g2, e2', rfl⟩ := liftS_some e2
      unfold crashNeedS withSoft at e3
      dsimp only at e3
      split at e3
      · rename_i hs
        by_cases ho : oL = o
        · exfalso
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
          obtain ⟨c0, h0', -⟩ := hI.2.2.1 oL c hc
          rw [hq.1 ho] at h0'; cases h0'
        · rw [if_neg ho] at e2'
          obtain ⟨rfl, hck⟩ := proxy_src e2'
          exact mw_softAsk I2 e3 (fun hm => Nat.lt_irrefl _ (hlt _ ((mem_flatten _ _).mp hm) ho))
            (fun _ => I2.root (hroot_of (hq.2 ho) L hne fun p hp => hlt p hp ho)) fun hd _ _ _ => Or.inr (hck hd)
      · exact (kcsMW_lift (Gs := Gs) (R := R) (g0 := g0) (sf0 := sf0) (by unfold crashNeed; exact NC.addOps' _ _)
          (by unfold crashNeed; exact rb_addOps _ _)).keep _ x s' e3 I2
    cases ned with
    | none =>
      simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e; exact I1
    | this r' =>
      exact (KCS.ite' _ (KCS.pure' _) (kcsMW_lift (NC.bind' (NC.ite' _ (NC.pure' _) (NC.proxy' _ _)) fun _ => NC.addOps' _ _)
        (rb_bind (rb_ite _ (rb_pure _) (rb_proxy _ _)) fun _ => rb_addOps _ _))).keep _ x s' e I1
    | pair p q => exact hC (by simp) e
    | both r' p q => exact hC (by simp) e⟩

/-- A lifted neutral step that grows `re` keeps the walk's invariant and the pending clause of `+mede`. -/
theorem mwp_lift {α : Type} {m : CM Map α} (hn : NC m) (hr : RB (Map := Map) m) {oL : Nat} {N : Need}
    {s s' : GenSf Map} {x : α} (e : liftS m s = some (x, s')) (hI : MW Gs R g0 sf0 s) (hP : MedeP oL s N) :
    MW Gs R g0 sf0 s' ∧ MedeP oL s' N ∧ ∃ g', m s.g = some (x, g') ∧ s' = ⟨g', s.soft⟩ := by
  have I' := (kcsMW_lift (Gs := Gs) (R := R) (g0 := g0) (sf0 := sf0) hn hr).keep _ _ _ e hI
  obtain ⟨g', e', rfl⟩ := liftS_some e
  exact ⟨I', hP.mono (.refl _) (hn.tg _ _ _ hI.1.lab e'), g', e', rfl⟩

/-- **`+crash-need` with an atom at `MW`** (track W28t, `+mede`'s ask): the atom goes by `imm` into a fresh
register at the soft entry's head, so the source is defined; a root of the entry at a pure path of the asked
need is in it (not as the fresh source); afterwards nothing is pending. -/
theorem mw_crashInl {oL n : Nat} {N : Need} {s s' : GenSf Map} {u : Unit}
    (e : (crashNeedS oL (Sum.inl n) N : CMS Map Unit) s = some (u, s')) (hI : MW Gs R g0 sf0 s)
    (hd : s.g.drop = false) (hb : ∀ p, NMem N p → p < R) (hP : MedeP oL s N) :
    MW Gs R g0 sf0 s' ∧ s'.g.drop = false ∧ MedeP oL s' Need.none := by
  unfold crashNeedS at e
  dsimp only at e
  rw [bindS_apply] at e
  obtain ⟨⟨r, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨I1, P1, g1, e1', rfl⟩ := mwp_lift NC.re' rb_re e1 hI hP
  obtain ⟨rfl, rfl⟩ := re_eq e1'
  have hne : ∀ p, NMem N p → p ≠ s.g.re := fun p hp h => by
    have := hb p hp; have := hI.2.2.2.2; omega
  have hout : s.g.re ∉ flattenNeed N := fun hm => hne _ ((mem_flatten _ _).mp hm) rfl
  unfold withSoft at e
  dsimp only at e
  split at e
  · rw [bindS_apply] at e
    obtain ⟨⟨h, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨c, hc, e2⟩ := Option.map_eq_some_iff.mp e2
    cases e2
    rw [bindS_apply] at e
    obtain ⟨⟨u2, s3⟩, e3, e4⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨I3, P3, g3, e3', rfl⟩ := mwp_lift (NC.addOps' _ _) (rb_addOps _ _) e3 I1 P1
    obtain ⟨b, -, hg⟩ := addOps_spec e3' hd
    have hd3 : g3.drop = false := by rw [hg]; exact hd
    have hdef : OpDefd g3.blocks s.g.re := by rw [hg]; exact opDefd_front _ rfl
    unfold softAsk at e4
    rw [if_neg (by simp [hd3])] at e4
    obtain ⟨c', hc', e4⟩ := Option.map_eq_some_iff.mp e4
    cases e4
    have hroot : c'.kin = 2 → ∀ r0, NRoot c'.ned r0 →
        r0 ∈ reqRegs s.g.re N ∨ r0 ∈ reqRegsC c' ∨ OpDefd g3.blocks r0 := fun hkin r0 hr0 => by
      rcases P3 c' hc' hkin r0 hr0 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (List.mem_filter.mpr ⟨(mem_flatten _ _).mpr h.nmem, by simpa using hne _ h.nmem⟩)
    refine ⟨mw_ask I3 hc' hout hroot fun _ => Or.inl hdef, hd3, fun c2 hc2 hkin r0 hr0 => ?_⟩
    simp only [HoonMap.get_put, if_pos] at hc2
    cases hc2
    rcases hroot hkin r0 hr0 with h | h | h
    · exact Or.inl (by unfold reqRegsC; exact List.mem_flatMap.mpr ⟨_, List.mem_cons_self .., h⟩)
    · exact Or.inl (reqRegsC_mono (fun q hq => List.mem_cons_of_mem _ hq) h)
    · exact Or.inr (Or.inl h)
  · rename_i hs
    obtain ⟨I2, -, g2, e2', rfl⟩ := mwp_lift (NC.addOps' _ _) (rb_addOps _ _) e I1 P1
    obtain ⟨b, -, hg⟩ := addOps_spec e2' hd
    refine ⟨I2, by rw [hg]; exact hd, fun c hc => ?_⟩
    simp [GenSf.isSoft, hc] at hs

/-- **`+mede`'s loop at `MW`** (track W28t): from the pending clause at the part `N`, the loop keeps `MW` at
every step and leaves nothing pending. -/
theorem mw_medeLoop (oL : Nat) : ∀ (som : Noun) (N : Need) {s s' : GenSf Map} {u : Unit},
    (medeLoopS oL som N : CMS Map Unit) s = some (u, s') → MW Gs R g0 sf0 s → s.g.drop = false →
    (∀ p, NMem N p → p < R) → MedeP oL s N → MW Gs R g0 sf0 s' ∧ s'.g.drop = false ∧ MedeP oL s' Need.none
  | _, Need.none, s, s', u, e, hI, hd, _, hP => by
    simp only [medeLoopS, pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e; exact ⟨hI, hd, hP⟩
  | som, Need.this r, s, s', u, e, hI, hd, _, hP => by
    unfold medeLoopS at e
    obtain ⟨I', P', g', e', rfl⟩ := mwp_lift (NC.addOps' _ _) (rb_addOps _ _) e hI hP
    obtain ⟨b, -, hg⟩ := addOps_spec e' hd
    have hdef : OpDefd g'.blocks r := by rw [hg]; exact opDefd_front _ rfl
    refine ⟨I', by rw [hg]; exact hd, fun c hc hkin r0 hr0 => ?_⟩
    rcases P' c hc hkin r0 hr0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · cases h; exact Or.inr (Or.inl hdef)
  | Noun.atom n, Need.pair p q, s, s', u, e, hI, hd, hb, hP => by
    unfold medeLoopS at e; exact mw_crashInl e hI hd hb hP
  | Noun.cell a b, Need.pair p q, s, s', u, e, hI, hd, hb, hP => by
    unfold medeLoopS at e
    rw [bindS_apply] at e
    obtain ⟨⟨u1, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    by_cases hp : p = Need.none
    · subst hp
      simp only [medeLoopS, pureS_apply, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨-, rfl⟩ := e1
      exact mw_medeLoop oL b q e2 hI hd (fun x hx => hb x (Or.inr hx)) fun c hc hkin r hr =>
        (hP c hc hkin r hr).imp_right (Or.imp_right fun h => by
          cases h with
          | hd h => cases h
          | tl h => exact h)
    · obtain ⟨I1, d1, P1⟩ := mw_medeLoop oL a p e1 hI hd (fun x hx => hb x (Or.inl hx)) fun c hc hkin r hr =>
        (hP c hc hkin r hr).imp_right (Or.imp_right fun h => by
          cases h with
          | hd h => exact h
          | tl h => exact absurd rfl hp)
      exact mw_medeLoop oL b q e2 I1 d1 (fun x hx => hb x (Or.inr hx)) P1.of_none
  | Noun.atom n, Need.both r p q, s, s', u, e, hI, hd, hb, hP => by
    unfold medeLoopS at e; exact mw_crashInl e hI hd hb hP
  | Noun.cell a b, Need.both r p q, s, s', u, e, hI, hd, hb, hP => by
    unfold medeLoopS at e
    rw [bindS_apply] at e
    obtain ⟨⟨u0, s0⟩, e0, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨I0, P0, g0', e0', rfl⟩ := mwp_lift (NC.addOps' _ _) (rb_addOps _ _) e0 hI hP
    obtain ⟨bl, -, hg⟩ := addOps_spec e0' hd
    have hd0 : g0'.drop = false := by rw [hg]; exact hd
    have hdef : OpDefd g0'.blocks r := by rw [hg]; exact opDefd_front _ rfl
    have P0' : MedeP oL ⟨g0', s.soft⟩ Need.none := fun c hc hkin r0 hr0 => by
      rcases P0 c hc hkin r0 hr0 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · cases h; exact Or.inr (Or.inl hdef)
    rw [bindS_apply] at e
    obtain ⟨⟨u1, s1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨I1, d1, P1⟩ := mw_medeLoop oL a p e1 I0 hd0 (fun x hx => hb x (Or.inr (Or.inl hx))) P0'.of_none
    exact mw_medeLoop oL b q e2 I1 d1 (fun x hx => hb x (Or.inr (Or.inr hx))) P1.of_none

/-- **`+mede`'s gate at `MW`** (track W28t): at a node meeting the node clause (`MQ`), with no drop.  A `%mean`
root kept by the node's sure need is at a pure path of the looked-at need (no looks: `SureOK.same`), so the
loop starts with it pending (`MedeP`); else it is in the `req` or defined already. -/
theorem kcsMW_medeGate (som : Noun) (o oL : Nat) (sur : Sure S) {R0 : Nat} (h0 : R0 ≤ R)
    (hq : MQ o R0 g0 sf0 oL sur) :
    KCS (fun t => MW Gs R g0 sf0 t ∧ t.g.drop = false)
      (do let ned ← liftS (sureRequireLook sur); medeLoopS oL som ned : CMS Map Unit) :=
  ⟨fun s x s' e0 hI0 => by
    obtain ⟨hI, hd⟩ := hI0
    rw [bindS_apply] at e0
    obtain ⟨⟨ned, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e0
    clear e0
    have I := (kcsMW_lift (Gs := Gs) (R := R) (g0 := g0) (sf0 := sf0) (nc_sureRequireLook sur)
      (rb_sureRequireLook sur)).keep s ned s1 e1 hI
    obtain ⟨g1, e1', rfl⟩ := liftS_some e1
    have L := sureRequireLook_spec e1'
    obtain ⟨k, hk⟩ := L.gen
    have hR : R ≤ g1.re := Nat.le_trans hI.2.2.2.2 L.le
    have I1 : MW Gs g1.re g0 sf0 ⟨g1, s.soft⟩ := ⟨I.1, I.2.1, I.2.2.1, I.2.2.2.1, Nat.le_refl _⟩
    have hd1 : g1.drop = false := by rw [hk]; exact hd
    by_cases hne : ned = Need.none
    · subst hne
      simp only [medeLoopS, pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact ⟨I, hd1⟩
    have hb : ∀ p, NMem ned p → p < g1.re := fun p hp => by
      rcases L.mem p hp with h | h
      · exact Nat.lt_of_lt_of_le (hq.2.2.1 p h) (Nat.le_trans h0 hR)
      · exact h.2
    have hP : MedeP oL ⟨g1, s.soft⟩ ned := fun c hc hkin r hr => by
      obtain ⟨c0, h0', ek, -, en, er⟩ := hI.2.2.1 oL c hc
      have hk0 : c0.kin = 2 := ek.symm.trans hkin
      rcases hq.2.1 c0 h0' hk0 (hq.1 c0 h0' hk0) r (by rw [← en]; exact hr) with h | h | h
      · obtain ⟨h1, h2⟩ := h
        have hsame : ned = sur.ned := L.same fun x hx => by rw [h2] at hx; cases hx
        rcases h1 with h1 | h1
        · exact absurd (hsame.trans h1) hne
        · exact Or.inr (Or.inr (by rw [hsame]; exact h1))
      · exact Or.inl (reqRegsC_mono er h)
      · exact Or.inr (Or.inl (by rw [hk]; exact hI.2.2.2.1.ops r h))
    obtain ⟨I', hd', -⟩ := mw_medeLoop oL som ned e I1 hd1 hb hP
    exact ⟨I'.weak hR, hd'⟩⟩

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
entry is at a label with no `%mean` entry.  Needs every `%mean` entry bonded (`Bonded`) before the step.  Track
C9s: the soft map grows by asks only (`SoftMono`, so `Bonded` is kept). -/
theorem mo_kerf {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hth : NoA nex.th)
    (s : GenSf Map) (x : Nat × Nat) (s' : GenSf Map) (e : kerfS nex s = some (x, s'))
    (D : DI ((nex.goal, R, γ) :: Gs) s) (M : MI ((nex.goal, R, γ) :: Gs) s) (O : OS ((nex.goal, R, γ) :: Gs) s)
    (hB : ∀ k, Bonded s.soft k) :
    MI ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' ∧
      OS ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' ∧ SoftMono s.soft s'.soft := by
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
  refine ⟨M2.frame (TieKeep.refl _) M2.lab (Nat.le_refl _) fun e' he' p hp => ?_, ?_, SM⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · rw [elEs_next] at hp
      rcases List.mem_append.mp hp with hp | hp
      · simp only [treeEs, entries_ofSure, List.mem_singleton] at hp
        subst hp
        exact Or.inr ⟨M2.tgtLt (Nat.le_refl _), Or.inr fun c hc hkin => absurd hkin (hno2 c hc)⟩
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
    MI ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s' ∧ OS ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s' ∧
      SoftMono s.soft s'.soft := by
  unfold lazyShutS withSoft at e
  dsimp only at e
  split at e
  · simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨M, O, .refl _⟩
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
  refine ⟨M2.frame (TieKeep.refl _) M2.lab (Nat.le_refl _) fun e' he' p hp => ?_, ?_, SM⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · simp only [elEs_next, List.flatMap_cons, List.mem_append] at hp
      rcases hp with hp | hp | hp
      · exact Or.inl ⟨_, List.mem_cons_self .., by
          simp only [elEs_next, List.flatMap_cons, List.mem_append]; exact Or.inl hp⟩
      · simp only [treeEs, entries_ofSure, List.mem_singleton] at hp
        subst hp
        exact Or.inr ⟨M2.tgtLt (Nat.le_refl _), Or.inr fun c hc hkin => absurd hkin (hno2 c hc)⟩
      · exact Or.inl ⟨_, List.mem_cons_self .., by
          simp only [elEs_next, List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inr hp)⟩
    · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', hp⟩
  · rw [os_cons, elTrees_next] at O2 ⊢
    simp only [List.cons_append] at O2 ⊢
    exact allOneSide_replace (A := [l0]) (t := laz) (B := R ++ Gs.flatMap elTrees) O2
      (fun l hl => by rw [entries_ofSure] at hl; cases hl)
      (by rw [entries_ofSure]; exact fun _ _ _ _ _ _ _ _ _ => List.Pairwise.nil)

/-- **`hcollapse` at `MI` and `OS`** (track W28s): the stack is kept; the walk over the top's tree with the
collapsed register at the collapse's label (`kcsMW_collapseGate`): its entries are the top's, the root's label
holds no soft entry (`hT`: the goal's target or the fresh `bo` that `+collapse-head` emits). -/
theorem mo_collapse {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : Option (Nat × Nat)) (s' : GenSf Map) (e : collapseLazyAtomLS nex s = some (x, s'))
    (D : DI ((nex.goal, R, γ) :: Gs) s) (M : MI ((nex.goal, R, γ) :: Gs) s) (O : OS ((nex.goal, R, γ) :: Gs) s)
    (hB : ∀ k, Bonded s.soft k) (hT : ∀ k, k = nex.th.there ∨ s.g.bo ≤ k → HoonMap.get s.soft k = Option.none) :
    MI ((nex.goal, R, γ) :: Gs) s' ∧ OS ((nex.goal, R, γ) :: Gs) s' ∧ SoftMono s.soft s'.soft := by
  unfold collapseLazyAtomLS at e
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at e; simp at e
  rw [if_neg ha] at e
  by_cases hne : noneEquivalentL nex.laz = true
  · rw [if_pos hne] at e
    simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨M, O, .refl _⟩
  rw [if_neg hne, bindS_apply] at e
  have I0 : MW ((nex.goal, R, γ) :: Gs) s.g.re s.g s.soft s := ⟨M, O, .refl _, .refl _, Nat.le_refl _⟩
  obtain ⟨⟨ned, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e
  have I1 := (kcsMW_lift (nc_sureRequireLook _) (rb_sureRequireLook _)).keep _ _ _ e1 I0
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  rw [bindS_apply] at e
  obtain ⟨⟨⟨r, there⟩, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
  have I2 := (kcsMW_lift (nc_collapseHead _ _) (rb_collapseHead _ _)).keep _ _ _ e2 I1
  obtain ⟨g2, e2', rfl⟩ := liftS_some e2
  have hbo1 : s.g.bo = g1.bo := by obtain ⟨k, rfl⟩ := (sureRequireLook_spec e1').gen; rfl
  have hthere : there = nex.th.there ∨ g1.bo ≤ there := by
    cases ned with
    | this r' =>
      simp only [collapseHead, pure_apply, Option.some.injEq, Prod.mk.injEq] at e2'
      exact Or.inl e2'.1.2.symm
    | none =>
      simp only [collapseHead] at e2'
      obtain ⟨r1, g1', e4, e5⟩ := bind_some e2'
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e5
      exact Or.inl e5.1.2.symm
    | pair a b =>
      simp only [collapseHead] at e2'
      obtain ⟨r1, g1', e4, e5⟩ := bind_some e2'
      obtain ⟨rfl, rfl⟩ := re_eq e4
      obtain ⟨o, g2', e6, e7⟩ := bind_some e5
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e7
      obtain ⟨⟨-, rfl⟩, -⟩ := e7
      exact Or.inr (Nat.le_of_eq (emit_lab e6).1.symm)
    | both r' a b =>
      simp only [collapseHead] at e2'
      obtain ⟨o, g2', e6, e7⟩ := bind_some e2'
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e7
      obtain ⟨⟨-, rfl⟩, -⟩ := e7
      exact Or.inr (Nat.le_of_eq (emit_lab e6).1.symm)
  dsimp only at e
  rw [bindS_apply, getS_apply] at e
  dsimp only [Option.bind] at e
  split at e
  · simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨I2.1, I2.2.1, I2.2.2.1⟩
  rw [bindS_apply] at e
  obtain ⟨⟨u, s3⟩, e3, e4⟩ := Option.bind_eq_some_iff.mp e
  clear e
  simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e4
  obtain ⟨rfl, rfl⟩ := e4
  have hsub : ∀ y ∈ treeEs nex.laz nex.th.there, y ∈ elEs ((nex.goal, R, γ) : GEl S Γ) := fun y hy => by
    simp only [elEs, NextL.goal, gTree_next, List.mem_append]; exact Or.inl hy
  have NT := nodes_all (nodes_tree D (List.mem_cons_self ..) hsub)
  have hT0 : HoonMap.get s.soft there = Option.none := hT there (hthere.imp_right fun h => by rw [hbo1]; exact h)
  have W := (kcsN_walkLazyS (I := MW ((nex.goal, R, γ) :: Gs) s.g.re s.g s.soft)
    (Q := fun oL sur => (oL = there → HoonMap.get s.soft oL = Option.none) ∧
      (oL ≠ there → MQ there s.g.re s.g s.soft oL sur))
    (fun oL sur hq => kcsMW_collapseGate r there oL sur (Nat.le_refl _) hq) there
    (mk ⟨Need.this r, nex.laz.sure.lok⟩ nex.laz.fork nex.laz.bond)
    ⟨⟨fun _ => hT0, fun h => absurd rfl h⟩, fun y hy => by
      rw [entries_mkSure] at hy
      have hy' : y ∈ treeEs nex.laz nex.th.there := List.mem_cons_of_mem _ hy
      exact ⟨fun h => by rw [h]; exact hT0, fun hne => ⟨hB y.1, M.tree _ (List.mem_cons_self ..) y (hsub y hy'),
        fun p hp => (NT y hy' p hp).1, fun h => absurd h hne⟩⟩⟩).keep _ _ _ e3 I2
  exact ⟨W.1, W.2.1, W.2.2.1⟩

#check @mo_lazyShut
#check @kcsMW_collapseGate
#check @mo_collapse

/-- **`hmede` at `MI` and `OS`** (track W28t): the hop (`mi_hop`, `os_hop`), then `+mede`'s walk over the top's
tree at the hop's label (`kcsMW_medeGate`: each node an entry of the top, its tree clause from `MI.tree`, its
registers below `re` from `DI`, the hop's label fresh so no `%mean` entry there), then the top's tree is the
bunt one (`mi_drop`, `os_drop`).  Needs every `%mean` entry bonded (`Bonded`) before the step. -/
theorem mo_mede {Γ : Type} (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hth : NoA th) (s : GenSf Map) (o : Nat) (s' : GenSf Map) (e : medeLS th som laz s = some (o, s'))
    (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s) (M : MI ((CGoalL.next laz th, R, γ) :: Gs) s)
    (O : OS ((CGoalL.next laz th, R, γ) :: Gs) s) (hB : ∀ k, Bonded s.soft k) :
    MI ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs) s' ∧
      OS ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs) s' ∧ SoftMono s.soft s'.soft := by
  unfold medeLS at e
  rw [bindS_apply] at e
  obtain ⟨⟨o1, s1⟩, e1, e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  have hj : ∀ j ∈ getJmps (⟨[], [], Termin.hop th⟩ : Blob).fin, NoA j := fun j hj => by
    simp [getJmps] at hj; subst hj; exact hth
  have M1 := mi_hop _ laz th R γ Gs rfl hj rfl s o1 s1 e1 M
  have O1 := os_hop _ laz th R γ Gs s o1 s1 e1 M O
  have D1 := di_hop _ laz th R γ Gs rfl hj rfl s o1 s1 e1 D
  rw [bindS_apply, getS_apply] at e
  dsimp only [Option.bind] at e
  rw [if_neg (by simp [D1.rg.drop])] at e
  rw [bindS_apply] at e
  obtain ⟨⟨u, s2⟩, e2, e⟩ := Option.bind_eq_some_iff.mp e
  simp only [pureS_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  obtain ⟨rfl, -⟩ := emit_lab e1'
  have hno : ∀ c, HoonMap.get s.soft s.g.bo = some c → c.kin ≠ 2 := M.noMeanAt hB (Nat.le_refl _)
  have hsub : ∀ y ∈ treeEs laz s.g.bo, y ∈ elEs ((CGoalL.next laz (jmp0 s.g.bo), R, γ) : GEl S Γ) :=
    fun y hy => by simp only [elEs, gTree_next, List.mem_append]; exact Or.inl hy
  have NT := nodes_all (nodes_tree D1 (List.mem_cons_self ..) hsub)
  have hn : Nodes (MQ s.g.bo g1.re g1 s.soft) s.g.bo laz := nodes_of fun y hy =>
    ⟨hB y.1, M1.tree _ (List.mem_cons_self ..) y (hsub y hy), fun p hp => (NT y hy p hp).1,
      fun h => by rw [h]; exact hno⟩
  have W := (kcsN_walkLazyS
    (I := fun t => MW ((CGoalL.next laz (jmp0 s.g.bo), R, γ) :: Gs) g1.re g1 s.soft t ∧ t.g.drop = false)
    (Q := MQ s.g.bo g1.re g1 s.soft)
    (fun oL sur hq => kcsMW_medeGate som s.g.bo oL sur (Nat.le_refl _) hq) s.g.bo laz hn).keep _ _ _ e2
    ⟨⟨M1, O1, .refl _, .refl _, Nat.le_refl _⟩, D1.rg.drop⟩
  exact ⟨mi_drop laz (jmp0 s.g.bo) R γ Gs _ W.1.1, os_drop laz (jmp0 s.g.bo) R γ Gs _ W.1.2.1, W.1.2.2.1⟩

#check @MW.root
#check @MedeP
#check @MedeP.mono
#check @MedeP.of_none
#check @mwp_lift
#check @mw_crashInl
#check @mw_medeLoop
#check @kcsMW_medeGate
#check @mo_mede

end Raw
end SkaModel
end Formalization
