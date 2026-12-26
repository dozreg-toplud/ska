import proofs.Total.Ret

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Totality of `+run`: `re-gen` in the frame, and `+kern-need`, `+kern`, `+kerf` return

The crash sites of these arms:

* `+kern-need` asserts that the source register is not the register it is about to fill (`crashM` in `kernLoop`
  and `kernBoth`: at a `%this`, at the register of a `%both`, at the fresh register of a pair, at a `%lax`);
* `+proxy` takes `got` of the tag of the lazy block;
* `+add-ops` takes `got` of the block;
* `+sure-require-look` asserts that no looked-at axis is 0 (`Look0`).

The first is excluded by the order of allocation: the registers of a need are below `re-gen`, the source is below
`re-gen` and not one of them (it is fresh, or a proxy made after the looks), and every register `+kern-need`
allocates is at or above `re-gen`.  So the frame gets `re-gen`:

* `OnlyRe g g'`: the step changed nothing but `re-gen`, which did not fall;
* `KeepsR g g'`: `Keeps g g'` and `re-gen` did not fall; `RetR m g` is `Ret` with it as the postcondition;
* `NeedOK n ned`: the registers of `ned` are below `n` and none is named twice; `RegsL n laz` the same for the sure
  part and every entry of a lazy need (what `GoalN.regs` and `GoalN.nodup` give).

One law of `proofs/Sound/Run` is used, through one adapter: `sureRequireLook_sem` (`proofs/Sound/Run/RunLook.lean`) in
`sureRequireLook_retR`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## `re-gen` in the frame -/

/-- The step changed nothing but `re-gen`, and `re-gen` did not fall. -/
def OnlyRe (g g' : Gen TM) : Prop := ∃ n, g.re ≤ n ∧ g' = { g with re := n }

theorem OnlyRe.refl (g : Gen TM) : OnlyRe g g := ⟨g.re, Nat.le_refl _, rfl⟩

theorem OnlyRe.trans {g g' g'' : Gen TM} (h : OnlyRe g g') (h' : OnlyRe g' g'') : OnlyRe g g'' := by
  obtain ⟨n, hn, rfl⟩ := h
  obtain ⟨m, hm, rfl⟩ := h'
  exact ⟨m, Nat.le_trans hn hm, rfl⟩

theorem OnlyRe.le {g g' : Gen TM} (h : OnlyRe g g') : g.re ≤ g'.re := by
  obtain ⟨n, hn, rfl⟩ := h
  exact hn

/-- One `+re`. -/
theorem OnlyRe.step (g : Gen TM) : OnlyRe g { g with re := g.re + 1 } := ⟨g.re + 1, Nat.le_succ _, rfl⟩

/-- `Keeps`, and `re-gen` did not fall. -/
structure KeepsR (g g' : Gen TM) : Prop where
  keep : Keeps g g'
  re : g.re ≤ g'.re

theorem KeepsR.refl (g : Gen TM) : KeepsR g g := ⟨Keeps.refl g, Nat.le_refl _⟩

theorem KeepsR.trans {g g' g'' : Gen TM} (h : KeepsR g g') (h' : KeepsR g' g'') : KeepsR g g'' :=
  ⟨h.keep.trans h'.keep, Nat.le_trans h.re h'.re⟩

theorem OnlyRe.keepsR {g g' : Gen TM} (h : OnlyRe g g') : KeepsR g g' := by
  obtain ⟨n, hn, rfl⟩ := h
  exact ⟨Keeps.same rfl rfl rfl (Nat.le_refl _), hn⟩

/-- The step returns, keeps the state in the sense of `Keeps`, and `re-gen` does not fall. -/
def RetR {α : Type} (m : CM TM α) (g : Gen TM) : Prop := Ret m g (fun _ g' => KeepsR g g')

theorem RetR.pure {α : Type} (a : α) (g : Gen TM) : RetR (Pure.pure a : CM TM α) g := Ret.pure (KeepsR.refl g)

theorem RetR.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} {g : Gen TM} (hm : RetR m g)
    (hf : ∀ a g', KeepsR g g' → RetR (f a) g') : RetR (m >>= f) g :=
  Ret.bind hm fun a g' k => (hf a g' k).mono fun _ _ k' => k.trans k'

/-- `+re` returns the old `re-gen` and adds one to it. -/
theorem re_retR (g : Gen TM) :
    Ret (re : CM TM Nat) g (fun r g' => r = g.re ∧ g' = { g with re := g.re + 1 }) := ⟨g.re, _, rfl, rfl, rfl⟩

/-- `+emit` returns: the label is `bo-gen`, it is a block afterwards, and `re-gen` is the same. -/
theorem emit_retR (b : Blob) (g : Gen TM) (hf : FinB g b) :
    Ret (emit b : CM TM Nat) g (fun o g' => KeepsR g g' ∧ o = g.bo ∧ Blk g' o ∧ g'.re = g.re) := by
  refine ((emit_ret b g hf).of_law (Q := fun _ g' => g'.re = g.re) fun o g' e => ?_).mono
    fun _ g' h => ⟨⟨h.1.1, Nat.le_of_eq h.2.symm⟩, h.1.2.1, h.1.2.2, h.2⟩
  have e' : some (g.bo, (if g.drop = true then { g with bo := g.bo + 1 }
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b })) = some (o, g') := e
  cases e'
  split <;> rfl

/-- `+emit` as a law: the label and the counters, whatever the block. -/
theorem emit_law {b : Blob} {g g' : Gen TM} {o : Nat} (e : emit b g = some (o, g')) :
    o = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.re = g.re := by
  have e' : some (g.bo, (if g.drop = true then { g with bo := g.bo + 1 }
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b })) = some (o, g') := e
  cases e'
  refine ⟨rfl, ?_, ?_⟩ <;> split <;> rfl

/-- `+emit` with the block it wrote: the block is at the label, and every other label is as it was.  For a later jump
with an argument into this block. -/
theorem emit_retC (b : Blob) (g : Gen TM) (hf : FinB g b) :
    Ret (emit b : CM TM Nat) g (fun o g' => KeepsR g g' ∧ o = g.bo ∧ Blk g' o ∧ g'.re = g.re ∧
      g'.bo = g.bo + 1 ∧ (g'.drop = true ∨ HoonMap.get g'.blocks g.bo = some b) ∧
      ∀ k, k ≠ g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k) := by
  refine ((emit_retR b g hf).of_law (Q := fun _ g' => g'.bo = g.bo + 1 ∧
    (g'.drop = true ∨ HoonMap.get g'.blocks g.bo = some b) ∧
    ∀ k, k ≠ g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k) fun o g' e => ?_).mono
    fun _ g' h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.1, h.2.2.1, h.2.2.2⟩
  have e' : some (g.bo, (if g.drop = true then { g with bo := g.bo + 1 }
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b })) = some (o, g') := e
  cases e'
  by_cases hd : g.drop = true
  · rw [ite_eq_left hd]; exact ⟨rfl, Or.inl hd, fun _ _ => rfl⟩
  · rw [ite_eq_right hd]
    refine ⟨rfl, Or.inr ?_, fun k hk => ?_⟩
    · show HoonMap.get (HoonMap.put g.blocks g.bo b) g.bo = some b
      rw [HoonMap.get_put, ite_eq_left rfl]
    · show HoonMap.get (HoonMap.put g.blocks g.bo b) k = HoonMap.get g.blocks k
      rw [HoonMap.get_put, ite_eq_right hk]

/-- `+add-ops` returns at a block, and `re-gen` is the same. -/
theorem addOps_retR {g : Gen TM} {o : Nat} (h : Blk g o) (ops : List Pole) :
    Ret (addOps o ops : CM TM Unit) g (fun _ g' => KeepsR g g' ∧ g'.re = g.re) := by
  refine ((addOps_ret h ops).of_law (Q := fun _ g' => g'.re = g.re) fun a g' e => ?_).mono
    fun _ g' h => ⟨⟨h.1, Nat.le_of_eq h.2.symm⟩, h.2⟩
  unfold addOps at e
  by_cases hd : g.drop = true
  · rw [ite_eq_left hd] at e
    cases e; rfl
  · rw [ite_eq_right hd] at e
    obtain ⟨b, -, eb⟩ := Option.map_eq_some_iff.mp e
    cases eb; rfl

/-- `+proxy` returns in a lazy block with a tag: the proxy is the old `re-gen`, and `re-gen` grows by one. -/
theorem proxy_retR {g : Gen TM} {o : Nat} (h : Tag g o) (r : Nat) :
    Ret (proxy r o : CM TM Nat) g (fun p g' => KeepsR g g' ∧ p = g.re ∧ g'.re = g.re + 1) := by
  refine ((proxy_ret h r).of_law (Q := fun p g' => p = g.re ∧ g'.re = g.re + 1) fun p g' e => ?_).mono
    fun _ g' h => ⟨⟨h.1, by rw [h.2.2]; exact Nat.le_succ _⟩, h.2⟩
  unfold proxy at e
  by_cases hd : g.drop = true
  · simp only [hd, ite_true] at e
    cases e; exact ⟨rfl, rfl⟩
  · simp only [hd, Bool.false_eq_true, ite_false] at e
    obtain ⟨t, -, et⟩ := Option.map_eq_some_iff.mp e
    cases et; exact ⟨rfl, rfl⟩

/-! ## `+kern-need` -/

/-- The registers of a need are below `n`, and none is named twice. -/
def NeedOK (n : Nat) (ned : Need) : Prop := (flattenNeed ned).Nodup ∧ ∀ x ∈ flattenNeed ned, x < n

theorem NeedOK.le {n n' : Nat} {ned : Need} (h : NeedOK n ned) (hle : n ≤ n') : NeedOK n' ned :=
  ⟨h.1, fun x hx => Nat.lt_of_lt_of_le (h.2 x hx) hle⟩

/-- The case `%both` of `+kern-need` returns when the source is not the register it fills and the loops for the
head and the tail return from a fresh source. -/
theorem kernBoth_ret {kh kt : Nat → List Pole → CM TM (List Pole)} {r d : Nat} (hrd : r ≠ d) (ops : List Pole)
    (g : Gen TM)
    (hkt : ∀ (x : Nat) (a : List Pole) (g1 : Gen TM), g.re ≤ x → x < g1.re →
      Ret (kt x a) g1 (fun _ g' => OnlyRe g1 g'))
    (hkh : ∀ (x : Nat) (a : List Pole) (g1 : Gen TM), g.re ≤ x → x < g1.re →
      Ret (kh x a) g1 (fun _ g' => OnlyRe g1 g')) :
    Ret (kernBoth r d kh kt ops) g (fun _ g' => OnlyRe g g') := by
  unfold kernBoth
  refine Ret.bind (re_retR g) fun rt g1 h => ?_
  obtain ⟨rfl, rfl⟩ := h
  refine Ret.bind (hkt g.re ops _ (Nat.le_refl _) (Nat.lt_succ_self _)) fun ops1 g2 h2 => ?_
  have l2 : g.re + 1 ≤ g2.re := h2.le
  refine Ret.bind (re_retR g2) fun rh g3 h => ?_
  obtain ⟨rfl, rfl⟩ := h
  refine Ret.bind (hkh g2.re _ _ (by omega) (Nat.lt_succ_self _)) fun ops2 g4 h4 => ?_
  rw [ite_eq_right hrd]
  exact Ret.pure ((((OnlyRe.step g).trans h2).trans (OnlyRe.step g2)).trans h4)

/-- **`+kern-need` returns**: the source register is below `re-gen` and is no register of the need, and the
registers of the need are below `re-gen`.  It changes nothing but `re-gen`. -/
theorem kernLoop_ret : ∀ (ned : Need) (r : Nat) (ops : List Pole) (g : Gen TM), r < g.re → r ∉ flattenNeed ned →
    (∀ x ∈ flattenNeed ned, x < g.re) → Ret (kernLoop r ned ops) g (fun _ g' => OnlyRe g g')
  | Need.none, r, ops, g, _, _, _ => by
    simp only [kernLoop]; exact Ret.pure (OnlyRe.refl g)
  | Need.this d, r, ops, g, _, hn, _ => by
    simp only [kernLoop]
    rw [ite_eq_right (fun e => hn (by simp [flattenNeed, e]))]
    exact Ret.pure (OnlyRe.refl g)
  | Need.pair p q, r, ops, g, hr, _, hlt => by
    simp only [kernLoop]
    refine Ret.bind (re_retR g) fun rn g0 h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine (kernBoth_ret (r := r) (d := g.re) (Nat.ne_of_lt hr) ops _ ?_ ?_).mono
      fun _ g' h => (OnlyRe.step g).trans h
    · intro x a g1 hx hx1
      have hx' : g.re + 1 ≤ x := hx
      exact kernLoop_ret q x a g1 hx1
        (fun hm => by have := hlt x (by simp [flattenNeed, hm]); omega)
        (fun y hy => by have := hlt y (by simp [flattenNeed, hy]); omega)
    · intro x a g1 hx hx1
      have hx' : g.re + 1 ≤ x := hx
      exact kernLoop_ret p x a g1 hx1
        (fun hm => by have := hlt x (by simp [flattenNeed, hm]); omega)
        (fun y hy => by have := hlt y (by simp [flattenNeed, hy]); omega)
  | Need.both d hh t, r, ops, g, _, hn, hlt => by
    simp only [kernLoop]
    refine kernBoth_ret (fun e => hn (by simp [flattenNeed, e])) ops g ?_ ?_
    · intro x a g1 hx hx1
      exact kernLoop_ret t x a g1 hx1
        (fun hm => by have := hlt x (by simp [flattenNeed, hm]); omega)
        (fun y hy => by have := hlt y (by simp [flattenNeed, hy]); omega)
    · intro x a g1 hx hx1
      exact kernLoop_ret hh x a g1 hx1
        (fun hm => by have := hlt x (by simp [flattenNeed, hm]); omega)
        (fun y hy => by have := hlt y (by simp [flattenNeed, hy]); omega)
  | Need.lax gg d hh t, r, ops, g, _, hn, _ => by
    simp only [kernLoop]
    rw [ite_eq_right (fun e => hn (by simp [flattenNeed, e]))]
    exact Ret.pure (OnlyRe.refl g)

theorem kernNeed_ret {ned : Need} {r : Nat} {g : Gen TM} (hr : r < g.re) (hn : r ∉ flattenNeed ned)
    (hlt : ∀ x ∈ flattenNeed ned, x < g.re) : Ret (kernNeed r ned) g (fun _ g' => OnlyRe g g') :=
  kernLoop_ret ned r [] g hr hn hlt

/-! ## `+sure-require-look`, with the law `sureRequireLook_sem` -/

/-- The adapter of `sureRequireLook_sem`: `+sure-require-look` returns under (LOOK0), changes nothing
but `re-gen`, and a register of the need it hands back is a register of the old need or a new one. -/
theorem sureRequireLook_retR {sur : Sure LS} (h0 : Look0 sur) {g : Gen TM} (hok : NeedOK g.re sur.ned) :
    Ret (sureRequireLook sur : CM TM (Need × List Pole)) g (fun nl g' => OnlyRe g g' ∧ (flattenNeed nl.1).Nodup ∧
      ∀ x ∈ flattenNeed nl.1, x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g'.re)) := by
  refine ((sureRequireLook_ret h0 g).of_law
    (fun nl g' e => sureRequireLook_sem sur g g' nl.1 nl.2 e hok.1 hok.2)).mono fun nl g' h => ?_
  obtain ⟨-, hg, hre, hnd', hreg, -⟩ := h
  exact ⟨⟨g'.re, hre, hg⟩, hnd', hreg⟩

/-! ## `+kern` and `+kerf` -/

/-- The registers of a lazy need are below `n`, and no need of it names a register twice: the sure part and
every entry. -/
def RegsL (n : Nat) (laz : Lazy LS) : Prop := NeedOK n laz.sure.ned ∧ ∀ e ∈ laz.ents, NeedOK n e.sure.ned

end Formalization.SkaModel.Total
