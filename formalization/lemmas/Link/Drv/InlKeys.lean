import lemmas.Link.Drv.Closing
import lemmas.Total.InlCache
import lemmas.Total.SccArm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The two defaults of `inlEnter` are never met (track DRV, run two)

`inlEnter` (`lemmas/Total/InstanceX.lean`), the model of `+inlined` on `inl.cache`, returns the cache as it was at
fuel 0, and at a bell with no entry in the code table it goes on without the walk.  The Hoon has no fuel, and at
such a bell `(~(got by code.long-ska) b)` (3340) crashes.  This file pays both sites, with no premise:

* **`inlEnterO`**: the arm with the two defaults turned into `none` (no return);
* **`inlEnterO_eq`**: where the model of the arm's product `inlinedM T S n b` returns, `inlEnterO` at the fuel `n`
  from `b` returns, and returns what `inlEnter` does, on every cache.  The reason: the two go down by one per
  candidate with the same test (`inlKids` is where `inlWalk` calls `rec`: `inlWalk_kids`), `inlinedM` is `none` at
  fuel 0 and at a bell with no code, and the walk is `none` as soon as the recursion is `none` at one candidate;
* **`inlWrite_faithful`**, **`inlWriteX_faithful`**: so for `inlWrite` over bells whose `T.inl` is `some`, at the
  table of the instance (under `InlInv`);
* **`sccE_inl`**, **`plan_new_inl`**, **`demandScc_new_inl`**: the bells that `inlWrite` is given have `T.inl = some`:
  a bell with a straight in the cache of `demandScc` and none in the start cache is a member of a class that the
  plan compiled at a miss (`class_drive`), and the final pass of a class reads `T.inl` of every member first
  (`Drv.doneMember`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-! ## The arm without the two defaults -/

/-- **`+inlined` entered at `b`, on `inl.cache`, with no default**: `none` at fuel 0 and at a bell with no entry in
the code table. -/
def inlEnterO (T : Drv.Tab) (S : Bell → List Bell × List Bell) : Nat → M Bell Nomm → Bell → Option (M Bell Nomm)
  | 0, _, _ => Option.none
  | n + 1, acc, b =>
    if Treap.has acc b then some acc
    else (T.code b).bind fun nm => ((inlKids T S nm).foldlM (inlEnterO T S n) acc).map fun a => inlPut T a b

/-- The walk of `+inlined` returns only if the recursion returns at every bell of `inlKids`. -/
theorem inlWalk_kids (T : Drv.Tab) (S : Bell → List Bell × List Bell) (rec : Bell → Option Nomm) :
    ∀ (nm r : Nomm), inlWalk T S rec nm = some r → ∀ c, c ∈ inlKids T S nm → (rec c).isSome = true := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro r h c hc
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    simp only [inlKids, List.mem_append] at hc
    obtain ⟨a, ha, d, hd, -⟩ := h
    rcases hc with hc | hc
    · exact ihp a ha c hc
    · exact ihq d hd c hc
  | n0 a => exact fun r h c hc => by simp [inlKids] at hc
  | n1 x => exact fun r h c hc => by simp [inlKids] at hc
  | n2 p q info ihp ihq =>
    intro r h c hc
    simp only [inlWalk, Option.bind_eq_some_iff] at h
    obtain ⟨p', hp, q', hq, h⟩ := h
    simp only [inlKids, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact ihp p' hp c hc
    · exact ihq q' hq c hc
    · cases info with
      | none => simp at hc
      | some ck =>
        obtain ⟨c0, k⟩ := ck
        dsimp only at h hc
        by_cases ht : inlTry T S q c0 k = true
        · rw [if_pos ht] at h hc
          have e : c = c0 := by simpa using hc
          subst e
          obtain ⟨m, hm, -⟩ := Option.map_eq_some_iff.mp h
          rw [hm]
          rfl
        · rw [if_neg ht] at hc
          simp at hc
  | n3 p ih =>
    intro r h c hc
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, -⟩ := h
    exact ih a ha c hc
  | n4 p ih =>
    intro r h c hc
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, -⟩ := h
    exact ih a ha c hc
  | n5 p q ihp ihq =>
    intro r h c hc
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    simp only [inlKids, List.mem_append] at hc
    obtain ⟨a, ha, d, hd, -⟩ := h
    rcases hc with hc | hc
    · exact ihp a ha c hc
    · exact ihq d hd c hc
  | n6 p q r0 ihp ihq ihr =>
    intro r h c hc
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    simp only [inlKids, List.mem_append] at hc
    obtain ⟨a, ha, d, hd, e, he, -⟩ := h
    rcases hc with (hc | hc) | hc
    · exact ihp a ha c hc
    · exact ihq d hd c hc
    · exact ihr e he c hc
  | n7 p q ihp ihq =>
    intro r h c hc
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    simp only [inlKids, List.mem_append] at hc
    obtain ⟨a, ha, d, hd, -⟩ := h
    rcases hc with hc | hc
    · exact ihp a ha c hc
    · exact ihq d hd c hc
  | n10 ax v q ihv ihq =>
    intro r h c hc
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    simp only [inlKids, List.mem_append] at hc
    obtain ⟨a, ha, d, hd, -⟩ := h
    rcases hc with hc | hc
    · exact ihv a ha c hc
    · exact ihq d hd c hc
  | n11s tag q body ih =>
    intro r h c hc
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, -⟩ := h
    exact ih a ha c hc
  | n11d tag hh q body ihh ihq =>
    intro r h c hc
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    simp only [inlKids, List.mem_append] at hc
    obtain ⟨a, ha, d, hd, -⟩ := h
    rcases hc with hc | hc
    · exact ihh a ha c hc
    · exact ihq d hd c hc
  | n12 p q ihp ihq =>
    intro r h c hc
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    simp only [inlKids, List.mem_append] at hc
    obtain ⟨a, ha, d, hd, -⟩ := h
    rcases hc with hc | hc
    · exact ihp a ha c hc
    · exact ihq d hd c hc
  | mean p b q body k ihp ihq =>
    intro r h c hc
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    simp only [inlKids, List.mem_append] at hc
    obtain ⟨a, ha, d, hd, -⟩ := h
    rcases hc with hc | hc
    · exact ihp a ha c hc
    · exact ihq d hd c hc

/-- A fold of `inlEnterO` over bells at which it is `inlEnter`. -/
theorem foldlM_enterO (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (I : Bell → Prop)
    (ih : ∀ (acc : M Bell Nomm) (b : Bell), I b → inlEnterO T S n acc b = some (inlEnter T S n acc b)) :
    ∀ (l : List Bell) (acc : M Bell Nomm), (∀ c, c ∈ l → I c) →
      l.foldlM (inlEnterO T S n) acc = some (l.foldl (inlEnter T S n) acc)
  | [], acc, _ => rfl
  | c :: l, acc, h => by
    rw [List.foldlM_cons, ih acc c (h c (by simp))]
    exact foldlM_enterO T S n I ih l _ (fun c' hc' => h c' (by simp [hc']))

/-- **Where the model of the arm's product returns, the arm meets neither default**, and `inlEnter` is the arm. -/
theorem inlEnterO_eq (T : Drv.Tab) (S : Bell → List Bell × List Bell) :
    ∀ (n : Nat) (acc : M Bell Nomm) (b : Bell), (inlinedM T S n b).isSome = true →
      inlEnterO T S n acc b = some (inlEnter T S n acc b)
  | 0, _, _, h => by
    rw [inlinedM] at h
    cases h
  | n + 1, acc, b, h => by
    rw [inlEnterO, inlEnter]
    by_cases hb : Treap.has acc b = true
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      rw [inlinedM] at h
      cases hc : T.code b with
      | none =>
        rw [hc] at h
        cases h
      | some nm =>
        rw [hc] at h
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
        have hk : ∀ c, c ∈ inlKids T S nm → (inlinedM T S n c).isSome = true :=
          inlWalk_kids T S (inlinedM T S n) nm r hr
        show ((inlKids T S nm).foldlM (inlEnterO T S n) acc).map (fun a => inlPut T a b) =
          some (inlPut T ((inlKids T S nm).foldl (inlEnter T S n) acc) b)
        rw [foldlM_enterO T S n (fun c => (inlinedM T S n c).isSome = true)
          (fun acc c hc => inlEnterO_eq T S n acc c hc) _ acc hk]
        rfl

/-- `+inlined` reads the code, the hot jets and the calls of the table only. -/
theorem inlinedM_withInl (T0 : Drv.Tab) (S : Bell → List Bell × List Bell) (rk : Bell → Nat) (n : Nat) (b : Bell) :
    inlinedM (withInl T0 S rk) S n b = inlinedM T0 S n b :=
  inlinedM_congr (T := T0) (T' := withInl T0 S rk) (S := S) (S' := S) (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ => rfl) (fun _ _ => rfl) n b trivial

/-- **`inlWrite` meets neither default** over bells at which the table's `inl` is `some`, at a fuel past the
depths of the table. -/
theorem inlWrite_faithful (T0 : Drv.Tab) (S : Bell → List Bell × List Bell) (rk : Bell → Nat) (n : Nat)
    (hrk : ∀ b, rk b ≤ n) (bs : List Bell) (inl : M Bell Nomm)
    (hbs : ∀ b, b ∈ bs → ((withInl T0 S rk).inl b).isSome = true) :
    bs.foldlM (inlEnterO (withInl T0 S rk) S (n + 1)) inl = some (inlWrite (withInl T0 S rk) S (n + 1) bs inl) := by
  unfold inlWrite
  refine foldlM_enterO _ S (n + 1) (fun b => ((withInl T0 S rk).inl b).isSome = true)
    (fun acc b hb => inlEnterO_eq _ S (n + 1) acc b ?_) bs inl hbs
  rw [inlinedM_withInl]
  have hb' : (inlinedM T0 S (rk b + 1) b).isSome = true := hb
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hb'
  have h2 := inlinedM_mono T0 S (rk b + 1) (n - rk b) b r hr
  have e : rk b + 1 + (n - rk b) = n + 1 := by have := hrk b; omega
  rw [e] at h2
  rw [h2]
  rfl

/-- **At the instance** (the table `tabX` of the state, under `InlInv`). -/
theorem inlWriteX_faithful {fS : SccFuel M} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)}
    {scc : M Bell Unit} {inl : M Bell Nomm} (hi : InlInv L j inl) (hT : SccT L.code (sccX fS L sccs scc))
    (bs : List Bell) (hbs : ∀ b, b ∈ bs → ((tabX fS L j sccs scc inl).inl b).isSome = true) :
    bs.foldlM (inlEnterO (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1)) inl =
      some (inlWrite (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) ((Treap.tap L.code).length + 1) bs inl) := by
  rw [tabX_eq hi hT] at hbs ⊢
  exact inlWrite_faithful (tab0X L j) (ordX fS L j sccs scc) (fun _ => (Treap.tap L.code).length) _
    (fun _ => Nat.le_refl _) bs inl hbs

/-! ## The bells `inlWrite` is given -/

/-- A fold in `Option` that returns ran its step at every element. -/
theorem foldlM_each {α β : Type} (f : α → β → Option α) :
    ∀ (l : List β) (x y : α), l.foldlM f x = some y → ∀ b, b ∈ l → ∃ x', (f x' b).isSome = true
  | [], _, _, _, b, hb => by simp at hb
  | a :: l, x, y, h, b, hb => by
    rw [List.foldlM_cons] at h
    have h' : (f x a).bind (l.foldlM f) = some y := h
    obtain ⟨z, hz, h2⟩ := Option.bind_eq_some_iff.mp h'
    rcases List.mem_cons.mp hb with e | hb
    · subst e
      exact ⟨x, by rw [hz]; rfl⟩
    · exact foldlM_each f l z y h2 b hb

/-- The member step at `%done` reads `T.inl` of the member first. -/
theorem doneS_inl {T : Drv.Tab} {scc : List Bell} {keep : Bool} {b : Bell} {C : Drv.Cache} {x : ESw}
    (h : (doneS T scc keep b C x).isSome = true) : (T.inl b).isSome = true := by
  unfold doneS Drv.doneMember at h
  cases hi : T.inl b with
  | some v => rfl
  | none =>
    rw [hi] at h
    cases h

/-- The final pass of a class reads `T.inl` of every member. -/
theorem finalE_inl {T : Drv.Tab} {scc : List Bell} {keep : Bool} {C : Drv.Cache} {x : ESw}
    {r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd} (h : finalE T scc keep C x = some r) :
    ∀ b, b ∈ scc → (T.inl b).isSome = true := by
  intro b hb
  unfold finalE at h
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨x', hx'⟩ := foldlM_each _ scc _ y hy b hb
  unfold finalOneE at hx'
  apply doneS_inl (keep := keep) (scc := scc) (C := C) (x := (x'.1, x'.2.2))
  cases hd : doneS T scc keep b C (x'.1, x'.2.2) with
  | some v => rfl
  | none =>
    rw [hd] at hx'
    cases hx'

/-- **The compile of a class that returned read `T.inl` of every member.** -/
theorem sccE_inl {T : Drv.Tab} {fuel : Nat} {scc order : List Bell} {C : Drv.Cache}
    {r : Drv.Tbl (Straight TM) × Drv.Tbl NeedOrd} (h : sccE T fuel scc order C = some r) :
    ∀ b, b ∈ scc → (T.inl b).isSome = true := by
  unfold sccE at h
  split at h
  · exact finalE_inl h
  · obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact finalE_inl h

/-- A bell with a straight in the plan's cache and none in the start cache has `T.inl`. -/
theorem plan_new_inl {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 U : Drv.Cache} (hS : ClsS S)
    (hI : PlanInv T S c0 U) {x : Bell} (hUx : (Drv.get U.nary x).isSome = true)
    (hc0 : Drv.get c0.nary x = Option.none) : (T.inl x).isSome = true := by
  obtain ⟨fuel, V, r, hsc, -⟩ := class_drive hS hI hUx hc0
  exact sccE_inl hsc x (hS.self x)

/-- **A bell with a straight in the cache of `demandScc` and none in the start cache has `T.inl`**: the roots of
`inlWrite` (`newBells`) do. -/
theorem demandScc_new_inl {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {N n : Nat} {b : Bell}
    {c0 cm : Drv.Cache} {log : List Drv.Ev} (hS : ClsS S) (hr : AskRank T S rk) (hN : rk b ≤ N)
    (hw : WholeS S c0) (hd : SureDom c0)
    (hm : demandScc T n (plan T S N b) (S b).1 c0 = some (cm, log)) {x : Bell}
    (hx : (Drv.get cm.nary x).isSome = true) (hc0 : Drv.get c0.nary x = Option.none) :
    (T.inl x).isSome = true := by
  unfold demandScc at hm
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨⟨U, lgU⟩, E⟩ := q
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  have hU : Drv.compileAll T n (plan T S N b) c0 [] = some (U, lgU) := by
    have := compileAllD_fst T n (plan T S N b) c0 []
    rw [hq] at this
    exact this.symm
  obtain ⟨hC, -⟩ := b1Ctx_plan hS hr hN hw hd hU
  have hx' : (Drv.get (U.nary.filter fun p => (Drv.get c0.nary p.1).isSome ||
      decide (p.1 ∈ wanted E (S b).1)) x).isSome = true := hx
  rw [get_filter_key (fun y => (Drv.get c0.nary y).isSome || decide (y ∈ wanted E (S b).1)) U.nary x] at hx'
  have hUx : (Drv.get U.nary x).isSome = true := by
    split at hx'
    · exact hx'
    · cases hx'
  exact plan_new_inl hC.cls hC.inv hUx hc0

end Formalization.Link

#print axioms Formalization.Link.inlEnterO_eq
#print axioms Formalization.Link.inlWriteX_faithful
#print axioms Formalization.Link.demandScc_new_inl
